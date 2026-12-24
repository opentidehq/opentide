//! HarfangLab's Sigma block in Tide objects (harfanglab-1.0, "Sigma language and dialect").
//!
//! `configurations.harfanglab.sigma` is Sigma, but not written as Sigma: its selections are a
//! list of `name`, `field`, `modifiers` and `value` entries, and deploy assembles them (with
//! the rule's `name`, `metadata.uuid`, `description`, `references.public`, `metadata.author`,
//! `metadata.created`, `metadata.modified`, `response.alert_severity` and the block's `tags`) into the one Sigma document it sends: `opentide-compile`'s
//! `harfanglab::sigma`. The one builder of that document ([`document::sigma`]) writes it here
//! too, and each run of it is mapped back to the byte of the file it comes from, so the Sigma
//! engine checks the document and each finding lands on the block field it is about:
//!
//! | The document's text | Its source | Part |
//! |---------------------|------------|------|
//! | the search identifier | `selections[i].name`, of the first entry with that name | written |
//! | the field name | `selections[i].field` | written |
//! | each modifier | `selections[i].modifiers[j]` | written |
//! | each value, or item of a list | `selections[i].value`, `value[k]` | written |
//! | the condition | `condition` | written |
//! | `category`, `product`, `service`, each when set | `logsource.category`, `logsource.product`, `logsource.service` | written |
//! | the `falsepositives` items | `false_positives[k]` | written |
//! | `title`, `id`, `description`, `author`, `tags` | the rule's `name`, `metadata.uuid`, `description`, `metadata.author`, the block's `tags` | synthetic, mapped byte for byte |
//! | the `references` items, `date`, `modified` | the values of `references.public`, `metadata.created`, `metadata.modified` | synthetic, mapped byte for byte |
//! | `level` | `response.alert_severity`, as deploy maps it | synthetic, on the field's value |
//! | every key, quote, indent and line break | no field | synthetic, on the field it introduces |
//!
//! A *written* part is the block's own text: the engine's tokens colour it and the editor
//! reads it as the Sigma document's. A *synthetic* part is text deploy writes or takes from
//! another field: it has no token and no cursor, so the Tide highlighting of the rule's own
//! fields stays, but a finding in it lands on the exact bytes the text comes from (a map entry
//! per byte, not one byte for the whole text), and on the `sigma` key when nothing applies.
//!
//! How entries are grouped, and what deploy refuses, is [`document::sigma`]'s to say: a field
//! written twice in one map is written twice here too, and the engine reports
//! `sigma_duplicate_key` on the second entry's `field`.
//!
//! One departure from the document deploy sends: its `status` (HarfangLab's own word for the
//! rule's `maturity`: `stable`, `testing`, `experimental`) is left out, because `testing` is
//! not a Sigma `status`, and the check of a word that is not the language's would only report
//! deploy's own spelling. `cargo test -p opentide-cli --test harfanglab_sigma` holds the rest
//! equal to the compiler's text.
//!
//! A block deploy cannot read (a missing `field`, YAML deploy cannot load) is not assembled:
//! the schema check reports it.

use std::collections::HashMap;
use std::rc::Rc;

use crate::tide::parts;
use crate::tide::yaml_keys::YamlKey;
use crate::tide::yaml_scalar::Scalar;
use crate::tide::yara::{by_path, escapes_of, find, path};
use crate::tide::{InjectedQuery, ScalarStyle};
use opentide_core::platform::PlatformId;
use opentide_core::tree::Node;
use opentide_core::{ByteSpan, Diagnostic, LanguageId};
use opentide_highlight::HighlightToken;
use opentide_schema::objects::platform::harfanglab::document::{
    self, At, FieldText, Form, Origin, Sink,
};

/// The block, from the rule's root.
const BLOCK: [&str; 3] = ["configurations", "harfanglab", "sigma"];

/// The source map of the document, as the builder writes it.
struct Mapping<'a> {
    source: &'a str,
    /// Each key by its path ([`by_path`]).
    index: HashMap<&'a [String], &'a YamlKey>,
    /// The `sigma` key's byte: where text no field holds points.
    host: usize,
    /// The assembled text and its map (`parts::Builder`, proved).
    b: parts::Builder,
    maps: HashMap<Vec<String>, Rc<[usize]>>,
    /// The source tokens a re-spelled scalar (`1.50`, written `1.5`; `True`, written `true`) stands
    /// for as a whole: a range inside the text is the whole token in the file.
    tokens: Vec<ByteSpan>,
}

/// Whether `field` is the block's own: its text is *written*, not taken from elsewhere.
fn is_written(field: &[String]) -> bool {
    field.len() > BLOCK.len() && field.iter().zip(BLOCK).all(|(a, b)| a == b)
}

impl<'a> Mapping<'a> {
    fn key(&self, field: &[String]) -> Option<&'a YamlKey> {
        self.index.get(field).copied()
    }

    /// The nearest key the file writes on the path to `field`, else the block's.
    fn anchor(&self, field: &[String]) -> usize {
        (1..=field.len())
            .rev()
            .find_map(|n| field.get(..n).and_then(|steps| self.key(steps)))
            .map_or(self.host, |key| key.key_start)
    }

    /// The source byte of each byte of what deploy writes for a field.
    ///
    /// The file's scalar byte for byte when it reads as that text. Another spelling of the value
    /// (`1.50`, written `1.5`) has every byte at the scalar's start, and the whole source token
    /// is the one thing any range of it stands for. The level word is deploy's: each of its bytes
    /// is on the byte of the severity it stands at, the last one for the rest. Else, a value the
    /// file writes in a form no scalar reads as, every byte is at the nearest key on the path
    /// (#4346).
    fn map(&mut self, value: FieldText<'_>) -> Rc<[usize]> {
        // A field has one text in a rule, so its map is worked out once.
        if let Some(map) = self.maps.get(value.field)
            && map.len() == value.text.len()
        {
            return Rc::clone(map);
        }
        let key = self.key(value.field);
        let read = key.and_then(|key| key.read(self.source));
        let len = value.text.len();
        let map: Vec<usize> = match value.form {
            // With the line breaks that end a block scalar, as deploy reads it.
            Form::Own => match read.map(Scalar::into_deployed) {
                Some((text, map)) if text == value.text && map.len() == len => map,
                _ => vec![self.anchor(value.field); len],
            },
            Form::Respelled => match (key, key.and_then(|key| key.scalar), read.as_ref()) {
                (Some(key), Some(at), Some(read)) => {
                    if is_written(value.field) && !key.item {
                        self.tokens.push(ByteSpan::new(at, read.end()));
                    }
                    vec![at; len]
                }
                _ => vec![self.anchor(value.field); len],
            },
            Form::Translated => {
                let own = read.as_ref().map_or(&[][..], |read| read.map());
                let host = key.map_or(self.host, |key| key.scalar.unwrap_or(key.key_start));
                (0..len)
                    .map(|i| own.get(i).or(own.last()).copied().unwrap_or(host))
                    .collect()
            }
        };
        let map: Rc<[usize]> = map.into();
        self.maps.insert(value.field.to_vec(), Rc::clone(&map));
        map
    }
}

impl Mapping<'_> {
    fn synthetic(&mut self, text: &str, host: usize, field: &[String]) {
        self.b = std::mem::take(&mut self.b).synthetic(text, host, field);
    }

    /// A field's own text, at `map`.
    fn push(&mut self, text: &str, map: &[usize], field: &[String]) {
        let synthetic = !is_written(field);
        self.b = std::mem::take(&mut self.b).push(text, map, field, synthetic);
    }
}

impl Sink for Mapping<'_> {
    fn run(&mut self, text: &str, origin: Origin<'_>) {
        match origin {
            Origin::Generated { field, at } => {
                let host = match at {
                    At::Field(at) => self.anchor(at),
                    At::Byte(value, byte) => {
                        self.map(value).get(byte).copied().unwrap_or(self.host)
                    }
                };
                self.synthetic(text, host, field);
            }
            Origin::Copied { value, from } => {
                let map = self.map(value);
                let map = map.get(from..from + text.len()).unwrap_or_default();
                self.push(text, map, value.field);
            }
            Origin::Escape { value, at } => {
                let host = self.map(value).get(at).copied().unwrap_or(self.host);
                self.push(text, &vec![host; text.len()], value.field);
            }
        }
    }
}

/// HarfangLab's `sigma` block as the Sigma document deploy sends, when `source` has one that
/// deploy reads. `source` loads as `root`.
pub(crate) fn assembled_injection(
    source: &str,
    keys: &[YamlKey],
    root: Option<Node<'_>>,
) -> Option<InjectedQuery> {
    let sigma_key = find(keys, &BLOCK)?;
    let mut mapping = Mapping {
        source,
        index: by_path(keys),
        host: sigma_key.key_start,
        b: parts::Builder::new(),
        maps: HashMap::new(),
        tokens: Vec::new(),
    };
    document::sigma::write(root?, None, &mut mapping)?;
    let Mapping { tokens, b, .. } = mapping;
    let (text, map, parts) = b.into_parts();
    let block_path = path(&BLOCK);
    // The written parts: every one is a field of the block (`selections`, `condition`,
    // `logsource`, `false_positives`), so the span is the block's own text.
    let mut real: Vec<usize> = parts
        .iter()
        .filter(|p| !p.synthetic)
        .flat_map(|p| map[p.start..p.end].iter().copied())
        .collect();
    if real.is_empty() {
        real.clone_from(&map);
    }
    let start = real.iter().copied().min()?;
    let end = real.iter().copied().max()? + 1;
    // A re-spelled scalar is plain (a number, a boolean), so no escape of its own overlaps the
    // token that stands for it whole.
    let mut decoded = escapes_of(source, keys.iter().filter_map(|k| k.scalar));
    decoded.extend(tokens);
    decoded.sort_by_key(|e| (e.start, e.end));
    decoded.dedup();
    Some(InjectedQuery {
        language: LanguageId::Sigma,
        platform: PlatformId::Harfanglab,
        field_path: block_path,
        inner: text.into(),
        host_map: map.into(),
        escapes: decoded.into(),
        host_span: ByteSpan::new(start, end),
        parts,
        style: ScalarStyle::Assembled,
        place: None,
    })
}

/// The engine's findings and tokens on an assembled block: the findings as they come (the
/// engine's ranges are in the assembled text, the caller maps them), the tokens trimmed to the
/// block's own text.
pub(crate) fn on_assembled(
    inj: &InjectedQuery,
    result: opentide_highlight::AnalyzeResult,
) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
    let tokens = tokens_on_assembled(inj, result.tokens);
    (result.diagnostics, tokens)
}

/// The tokens of the Sigma engine on an assembled block, on the bytes the author wrote: a
/// token that starts in text deploy writes (the quote before a value) starts where the block's
/// own text does, and none runs past the part it starts in. A token with no text of the block
/// is dropped.
pub(crate) fn tokens_on_assembled(
    inj: &InjectedQuery,
    tokens: Vec<HighlightToken>,
) -> Vec<HighlightToken> {
    tokens
        .into_iter()
        .filter_map(|mut token| {
            let end = token.span.end.min(inj.inner.len());
            let start = (token.span.start..end).find(|&i| !inj.is_synthetic(i))?;
            let part_end = inj.part_at(start).map_or(end, |p| p.end);
            token.span = ByteSpan::new(start, end.min(part_end));
            Some(token)
        })
        .collect()
}

#[cfg(test)]
#[expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
mod tests {
    use super::*;
    use crate::tide::remap_span;
    use crate::tide::yaml_keys::mapping_keys;

    fn rule(block: &str) -> String {
        format!(
            "name: Whoami\nmetadata:\n  uuid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e\n  author: Me\ndescription: Desc\nresponse:\n  alert_severity: High\nconfigurations:\n  harfanglab:\n    status: STAGING\n    sigma:\n{block}"
        )
    }

    const BASIC: &str = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: selection\n          field: Image\n          modifiers: [endswith]\n          value: '\\whoami.exe'\n        - name: selection\n          field: ParentImage\n          value: cmd.exe\n        - name: filter\n          field: User\n          value: SYSTEM\n      condition: selection and not filter\n      false_positives:\n        - admins\n";

    fn assemble(source: &str) -> Option<InjectedQuery> {
        let root = crate::tide::yaml::parse(source)?;
        assembled_injection(source, &mapping_keys(source), Some(root.node()))
    }

    /// The source text an inner range maps to.
    fn source_of<'a>(source: &'a str, inj: &InjectedQuery, needle: &str, nth: usize) -> &'a str {
        let at = inj
            .inner
            .match_indices(needle)
            .nth(nth)
            .unwrap_or_else(|| panic!("{needle:?} not in {}", inj.inner))
            .0;
        let span = remap_span(inj, ByteSpan::new(at, at + needle.len()));
        &source[span.start..span.end]
    }

    #[test]
    fn the_block_is_assembled_as_deploy_writes_it() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        assert_eq!(
            &*inj.inner,
            "title: Whoami\nid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e\ndescription: Desc\n\
             author: Me\nlogsource:\n    category: process_creation\n    product: windows\n\
             detection:\n    selection:\n        Image|endswith: \\whoami.exe\n\
             \x20       ParentImage: cmd.exe\n    filter:\n        User: SYSTEM\n\
             \x20   condition: selection and not filter\nfalsepositives:\n    - admins\nlevel: high\n"
        );
        assert_eq!(inj.language, LanguageId::Sigma);
        assert_eq!(inj.platform, PlatformId::Harfanglab);
        assert_eq!(inj.field_path, BLOCK);
        assert_eq!(inj.style, ScalarStyle::Assembled);
    }

    /// Every byte of the document maps onto a byte of the file, the written parts onto the
    /// same byte, and the parts cover the text.
    #[test]
    fn written_bytes_are_the_files_bytes() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        assert_eq!(inj.host_map.len(), inj.inner.len());
        for part in &inj.parts {
            if part.synthetic {
                continue;
            }
            for at in part.start..part.end {
                let host = inj.host_map[at];
                assert_eq!(inj.inner.as_bytes()[at], source.as_bytes()[host], "{at}");
            }
        }
        let covered: usize = inj.parts.iter().map(|p| p.end - p.start).sum();
        assert_eq!(covered, inj.inner.len());
    }

    #[test]
    fn each_piece_maps_onto_its_block_field() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        assert_eq!(
            source_of(&source, &inj, "selection and not filter", 0),
            "selection and not filter"
        );
        // The identifier of two entries is the first's name; `filter` the condition names is the
        // one in the condition, and the key of the third entry.
        let first = source.find("name: selection").unwrap() + "name: ".len();
        let key = inj.inner.find("    selection:").unwrap() + 4;
        let span = remap_span(&inj, ByteSpan::new(key, key + 9));
        assert_eq!((span.start, span.end), (first, first + 9));
        assert_eq!(source_of(&source, &inj, "Image", 0), "Image");
        assert_eq!(source_of(&source, &inj, "endswith", 0), "endswith");
        assert_eq!(source_of(&source, &inj, "ParentImage", 0), "ParentImage");
        assert_eq!(source_of(&source, &inj, "windows", 0), "windows");
        assert_eq!(
            source_of(&source, &inj, "process_creation", 0),
            "process_creation"
        );
        assert_eq!(source_of(&source, &inj, "cmd.exe", 0), "cmd.exe");
        assert_eq!(source_of(&source, &inj, "admins", 0), "admins");
        // The quoted value's text, an escaped backslash being the one backslash.
        assert_eq!(source_of(&source, &inj, "whoami.exe", 0), "whoami.exe");
        // The rule's own fields, byte for byte.
        assert_eq!(source_of(&source, &inj, "Whoami", 0), "Whoami");
        assert_eq!(
            source_of(&source, &inj, "0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e", 0),
            "0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e"
        );
        // The level is deploy's word for `alert_severity`: on its value.
        assert_eq!(source_of(&source, &inj, "high", 0), "High");
    }

    /// The text deploy writes before a piece points at the piece's first byte.
    #[test]
    fn the_text_before_a_piece_points_at_the_pieces_first_byte() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        let title = inj.inner.find("title: ").unwrap();
        assert_eq!(inj.host_map[title], source.find("Whoami").unwrap());
        let pipe = inj.inner.find("|endswith").unwrap();
        assert_eq!(inj.host_map[pipe], source.find("endswith").unwrap());
    }

    /// #4720: the same block with its mappings in flow form is the same document, each value on
    /// the bytes that write it.
    #[test]
    fn a_block_in_flow_form_is_assembled_as_the_block_form() {
        let block = "      logsource:\n        category: c\n        product: p\n      selections:\n        - name: a\n          field: F\n          value: x1\n      condition: a\n";
        let flow = "      logsource: {category: c, product: p}\n      selections: [{name: a, field: F, value: x1}]\n      condition: a\n";
        let source = rule(flow);
        let inj = assemble(&source).unwrap();
        assert_eq!(inj.inner, assemble(&rule(block)).unwrap().inner);
        assert_eq!(source_of(&source, &inj, "x1", 0), "x1");
    }

    /// A value under a comment that a tab indents is on its own byte.
    #[test]
    fn a_number_under_a_comment_a_tab_indents_is_on_its_byte() {
        let source = rule(&BASIC.replace(
            "          value: SYSTEM\n",
            "          value:\n            \t# five\n            5\n",
        ));
        let inj = assemble(&source).unwrap();
        let at = inj.inner.find("User: 5").unwrap() + "User: ".len();
        let five = source.find(" 5\n").unwrap() + 1;
        let span = remap_span(&inj, ByteSpan::new(at, at + 1));
        assert_eq!((span.start, span.end), (five, five + 1));
    }

    /// The block's span runs from its first written byte to its last: deploy's text and the
    /// rule's other fields around it are not the block's.
    #[test]
    fn the_host_span_is_the_written_text_of_the_block() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        let start = source.find("process_creation").unwrap();
        let end = source.find("admins").unwrap() + "admins".len();
        assert_eq!((inj.host_span.start, inj.host_span.end), (start, end));
    }

    fn path_at(inj: &InjectedQuery, needle: &str, nth: usize) -> Vec<String> {
        let at = inj.inner.match_indices(needle).nth(nth).unwrap().0;
        inj.part_at(at).unwrap().field_path.clone()
    }

    #[test]
    fn each_piece_is_attributed_to_its_field() {
        let source = rule(BASIC);
        let inj = assemble(&source).unwrap();
        let sigma = |tail: &[&str]| -> Vec<String> {
            BLOCK.iter().chain(tail).map(|s| (*s).to_owned()).collect()
        };
        assert_eq!(
            path_at(&inj, "Image", 0),
            sigma(&["selections", "0", "field"])
        );
        assert_eq!(
            path_at(&inj, "endswith", 0),
            sigma(&["selections", "0", "modifiers", "0"])
        );
        assert_eq!(
            path_at(&inj, "ParentImage", 0),
            sigma(&["selections", "1", "field"])
        );
        assert_eq!(
            path_at(&inj, "SYSTEM", 0),
            sigma(&["selections", "2", "value"])
        );
        assert_eq!(path_at(&inj, "selection and", 0), sigma(&["condition"]));
        assert_eq!(
            path_at(&inj, "windows", 0),
            sigma(&["logsource", "product"])
        );
        assert_eq!(path_at(&inj, "admins", 0), sigma(&["false_positives", "0"]));
        assert_eq!(path_at(&inj, "Whoami", 0), vec!["name".to_owned()]);
        // Text deploy writes belongs to the field it introduces.
        assert_eq!(path_at(&inj, "detection:", 0), sigma(&[]));
        assert_eq!(
            path_at(&inj, "level: high", 0),
            ["response", "alert_severity"]
        );
        // The rule's own text is not written: no token, no cursor.
        assert!(inj.is_synthetic(inj.inner.find("Whoami").unwrap()));
        assert!(!inj.is_synthetic(inj.inner.find("Image").unwrap()));
    }

    #[test]
    fn two_entries_of_one_name_merge_but_a_repeated_key_is_kept() {
        let block = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: s\n          field: Image\n          value: a\n        - name: s\n          field: Image\n          value: b\n        - name: s\n          field: Image\n          modifiers:\n            - endswith\n          value: c\n      condition: s\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains(
                "    s:\n        Image: a\n        Image: b\n        Image|endswith: c\n    condition: s\n"
            ),
            "{}",
            inj.inner
        );
        // The second `Image` is the second entry's field.
        let second = inj.inner.match_indices("Image").nth(1).unwrap().0;
        assert_eq!(
            inj.part_at(second).unwrap().field_path,
            [BLOCK.as_slice(), &["selections", "1", "field"]].concat()
        );
        let span = remap_span(&inj, ByteSpan::new(second, second + 5));
        let expect = source.match_indices("field: Image").nth(1).unwrap().0 + "field: ".len();
        assert_eq!((span.start, span.end), (expect, expect + 5));
    }

    #[test]
    fn values_are_written_by_their_type() {
        let block = "      logsource:\n        category: network_connection\n        product: windows\n      selections:\n        - name: a\n          field: DestinationPort\n          value: 4444\n        - name: a\n          field: Initiated\n          value: true\n        - name: a\n          field: Image\n          modifiers: [contains, all]\n          value:\n            - ' -enc'\n            - 'yes'\n            - '5'\n        - name: a\n          field: CommandLine\n          value: \"a\\tb\"\n      condition: a\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains(
                "    a:\n        DestinationPort: 4444\n        Initiated: true\n        Image|contains|all:\n            - \" -enc\"\n            - \"yes\"\n            - \"5\"\n        CommandLine: \"a\\tb\"\n    condition: a\n"
            ),
            "{}",
            inj.inner
        );
        // `\t` decoded from the file's escape is written as an escape: the one tab.
        assert_eq!(source_of(&source, &inj, "yes", 0), "yes");
        assert_eq!(
            path_at(&inj, "all", 0),
            [BLOCK.as_slice(), &["selections", "2", "modifiers", "1"]].concat()
        );
    }

    /// A number or a boolean the file spells differently from deploy's text (`1.50`, `0x10`,
    /// `True`) is the one token in the file: a range of any part of it, not just its first
    /// byte.
    #[test]
    fn a_respelled_scalar_maps_to_its_whole_token() {
        let block = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: a\n          field: Ratio\n          value: 1.50\n        - name: a\n          field: Mask\n          value: 0x10\n        - name: a\n          field: Flag\n          value: True\n        - name: a\n          field: Plain\n          value: 42\n      condition: a\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains(
                "        Ratio: 1.5\n        Mask: 16\n        Flag: true\n        Plain: 42\n"
            ),
            "{}",
            inj.inner
        );
        let span_of = |at: usize, len: usize| {
            let span = remap_span(&inj, ByteSpan::new(at, at + len));
            &source[span.start..span.end]
        };
        let at = inj.inner.find("1.5").unwrap();
        for (from, len) in [(0, 3), (0, 1), (1, 1), (2, 1), (1, 2), (0, 2)] {
            assert_eq!(span_of(at + from, len), "1.50", "{from}+{len}");
        }
        let at = inj.inner.find("16").unwrap();
        assert_eq!(span_of(at + 1, 1), "0x10");
        assert_eq!(span_of(at, 2), "0x10");
        let at = inj.inner.find("true").unwrap();
        assert_eq!(span_of(at + 3, 1), "True");
        assert_eq!(span_of(at, 4), "True");
        // A number written as the text is: byte for byte, not the whole token.
        let at = inj.inner.find("42").unwrap();
        assert_eq!(span_of(at + 1, 1), "2");
    }

    #[test]
    fn a_multi_line_condition_is_a_block_scalar() {
        let block = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: a\n          field: Image\n          value: x\n      condition: |\n        a\n        and not b\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner
                .contains("    condition: |\n        a\n        and not b\nlevel"),
            "{}",
            inj.inner
        );
        assert_eq!(source_of(&source, &inj, "and not b", 0), "and not b");
    }

    /// A list item with a line break is a literal block under its dash, as deploy writes it (an
    /// indentation indicator when it starts with a blank), and each of its bytes maps to the
    /// byte of the file it is.
    #[test]
    fn a_list_item_with_line_breaks_is_a_block_scalar_on_its_own_bytes() {
        let block = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: a\n          field: CommandLine\n          modifiers: [contains, all]\n          value:\n            - |-\n              line one\n              line two\n            - \" lead\\nnext\"\n            - \"last\\n\"\n      condition: a\n      false_positives:\n        - |\n          fp one\n          fp two\n        - \"\\nfp three\"\n";
        let source = rule(block);
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains(
                "        CommandLine|contains|all:\n            - |-\n                line one\n                line two\n            - |4-\n                 lead\n                next\n            - |\n                last\n    condition: a\nfalsepositives:\n    - |\n        fp one\n        fp two\n    - |-\n\n        fp three\nlevel: high\n"
            ),
            "{}",
            inj.inner
        );
        for (needle, nth) in [
            ("line one", 0),
            ("line two", 0),
            ("lead", 0),
            ("next", 0),
            ("last", 0),
            ("fp one", 0),
            ("fp two", 0),
            ("fp three", 0),
        ] {
            assert_eq!(source_of(&source, &inj, needle, nth), needle, "{needle}");
        }
        // A range inside a block item, off its start, is the bytes of the file it stands on.
        let at = inj.inner.find("two\n            - |4-").unwrap();
        let span = remap_span(&inj, ByteSpan::new(at, at + 3));
        assert_eq!(&source[span.start..span.end], "two");
        // The bytes the items write themselves are the file's (but a line break an escape stands
        // for, which is a byte of the escape).
        for part in inj.parts.iter().filter(|p| !p.synthetic) {
            for at in part.start..part.end {
                if inj.inner.as_bytes()[at] == b'\n' && source.as_bytes()[inj.host_map[at]] != b'\n'
                {
                    continue;
                }
                assert_eq!(
                    inj.inner.as_bytes()[at],
                    source.as_bytes()[inj.host_map[at]],
                    "{at}"
                );
            }
        }
    }

    #[test]
    fn a_block_deploy_cannot_read_is_not_assembled() {
        let missing_field = "      logsource:\n        category: c\n        product: p\n      selections:\n        - name: a\n          value: x\n      condition: a\n";
        assert!(assemble(&rule(missing_field)).is_none());
        let missing_name = "      logsource:\n        category: c\n        product: p\n      selections:\n        - field: F\n          value: x\n      condition: a\n";
        assert!(assemble(&rule(missing_name)).is_none());
        let no_logsource = "      selections:\n        - name: a\n          field: F\n          value: x\n      condition: a\n";
        assert!(assemble(&rule(no_logsource)).is_none());
        let map_value = "      logsource:\n        category: c\n        product: p\n      selections:\n        - name: a\n          field: F\n          value:\n            k: v\n      condition: a\n";
        assert!(assemble(&rule(map_value)).is_none());
        // A log source with neither a category nor a service, or an empty service, is refused
        // by the model (harfanglab-1.0 1.14), but deploy would send it a document, so it is
        // assembled; a service alone is written after the product. A `null` category or
        // service (empty, `~`, `null`) is unset, as a key left out is.
        let tail = "      selections:\n        - name: a\n          field: F\n          value: x\n      condition: a\n";
        for (logsource, written) in [
            ("      logsource:\n        product: p\n", "    product: p\n"),
            (
                "      logsource:\n        category:\n        product: p\n        service: ~\n",
                "    product: p\n",
            ),
            (
                "      logsource:\n        category: null\n        product: p\n",
                "    product: p\n",
            ),
            (
                "      logsource:\n        product: p\n        service: ''\n",
                "    product: p\n    service: \"\"\n",
            ),
            (
                "      logsource:\n        category: c\n        product: p\n        service: \"\"\n",
                "    category: c\n    product: p\n    service: \"\"\n",
            ),
        ] {
            let inj = assemble(&rule(&format!("{logsource}{tail}"))).expect(logsource);
            let want = format!("logsource:\n{written}detection:\n");
            assert!(inj.inner.contains(&want), "{}", inj.inner);
        }
        let service = assemble(&rule(&format!(
            "      logsource:\n        service: security\n        product: p\n{tail}"
        )))
        .unwrap();
        assert!(
            service
                .inner
                .contains("logsource:\n    product: p\n    service: security\ndetection:\n"),
            "{}",
            service.inner
        );
        for (logsource, written) in [
            (
                "      logsource:\n        category:\n        product: p\n        service: security\n",
                "logsource:\n    product: p\n    service: security\ndetection:\n",
            ),
            (
                "      logsource:\n        category: ~\n        product: p\n        service: security\n",
                "logsource:\n    product: p\n    service: security\ndetection:\n",
            ),
            (
                "      logsource:\n        category: c\n        product: p\n        service: null\n",
                "logsource:\n    category: c\n    product: p\ndetection:\n",
            ),
            (
                "      logsource:\n        category: c\n        product: p\n        service:\n",
                "logsource:\n    category: c\n    product: p\ndetection:\n",
            ),
        ] {
            let assembled = assemble(&rule(&format!("{logsource}{tail}"))).unwrap();
            assert!(
                assembled.inner.contains(written),
                "{logsource}: {}",
                assembled.inner
            );
        }
        assert!(
            assemble("name: x\nconfigurations:\n  harfanglab:\n    yara:\n      signature: a\n")
                .is_none()
        );
        assert!(assemble("a: [\n").is_none());
    }

    #[test]
    fn the_level_is_the_default_without_a_severity() {
        let source = rule(BASIC).replace("response:\n  alert_severity: High\n", "");
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.ends_with("level: informational\n"),
            "{}",
            inj.inner
        );
        let source = rule(BASIC).replace("High", "Weird");
        let inj = assemble(&source).unwrap();
        assert!(inj.inner.ends_with("level: medium\n"), "{}", inj.inner);
    }

    #[test]
    fn each_alert_severity_is_its_sigma_level() {
        for (severity, level) in [
            ("Informational", "informational"),
            ("Low", "low"),
            ("Medium", "medium"),
            ("High", "high"),
            ("Critical", "critical"),
        ] {
            let source = rule(BASIC).replace("High", severity);
            let inj = assemble(&source).unwrap();
            assert!(
                inj.inner.ends_with(&format!(
                    "\nfalsepositives:\n    - admins\nlevel: {level}\n"
                )),
                "{severity}: {}",
                inj.inner
            );
        }
    }

    /// A name's entries are one map only when none has a `group`: with one group they are a list
    /// of one map, and with an entry outside every group, a list of that entry's map and the
    /// group's.
    #[test]
    fn a_grouped_name_is_a_list_of_one_map_per_group() {
        let detection = |first: &str| {
            let source = rule(&format!(
                "      logsource:\n        category: c\n        product: p\n      selections:\n        - name: s\n{first}          field: F\n          value: v\n        - name: s\n          group: g\n          field: G\n          value: w\n      condition: s\n"
            ));
            let inner = assemble(&source).unwrap().inner;
            let from = inner.find("detection:\n").unwrap();
            let to = inner.find("level:").unwrap();
            inner[from..to].to_owned()
        };
        assert_eq!(
            detection("          group: g\n"),
            "detection:\n    s:\n        - F: v\n          G: w\n    condition: s\n"
        );
        assert_eq!(
            detection(""),
            "detection:\n    s:\n        - F: v\n        - G: w\n    condition: s\n"
        );
    }

    /// #4286's review: a datetime `created` or `modified` is sent as its day, which maps onto the
    /// first ten bytes of the file's value; an empty or missing date is no key.
    #[test]
    fn a_date_is_its_day_and_an_empty_or_missing_date_is_none() {
        let with =
            |dates: &str| rule(BASIC).replace("  author: Me\n", &format!("  author: Me\n{dates}"));
        let source = with("  created: 2026-01-01T10:00:00Z\n  modified: 2026-02-03 04:05:06\n");
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner
                .contains("\ndate: \"2026-01-01\"\nmodified: \"2026-02-03\"\n"),
            "{}",
            inj.inner
        );
        assert_eq!(source_of(&source, &inj, "2026-01-01", 0), "2026-01-01");
        assert_eq!(source_of(&source, &inj, "2026-02-03", 0), "2026-02-03");
        assert!(!inj.inner.contains("10:00"), "{}", inj.inner);
        // A date is kept whole.
        let source = with("  created: 2026-01-01\n");
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner.contains("\ndate: \"2026-01-01\"\n"),
            "{}",
            inj.inner
        );
        assert!(!inj.inner.contains("modified:"), "{}", inj.inner);
        // Empty, or missing: neither key.
        for dates in ["  created: ''\n  modified: \"\"\n", ""] {
            let inj = assemble(&with(dates)).unwrap();
            for key in ["\ndate:", "\nmodified:"] {
                assert!(!inj.inner.contains(key), "{dates:?}: {}", inj.inner);
            }
        }
    }

    /// #4346, #4720: a reference the file writes in a flow mapping or through an alias is
    /// deploy's text, on the bytes that write it, as one in block form is.
    #[test]
    fn a_reference_in_any_yaml_form_is_deploys_text_where_it_is_written() {
        let with = |references: &str| {
            rule(BASIC).replace("response:\n", &format!("{references}response:\n"))
        };
        let flow = with("references:\n  public: {1: https://a.example/x}\n");
        let inj = assemble(&flow).unwrap();
        assert!(
            inj.inner
                .contains("\nreferences:\n    - https://a.example/x\n"),
            "{}",
            inj.inner
        );
        assert_eq!(
            source_of(&flow, &inj, "https://a.example/x", 0),
            "https://a.example/x"
        );
        // Through an alias: the anchor's value.
        let alias = with("x: &u https://a.example/y\nreferences:\n  public:\n    1: *u\n");
        let inj = assemble(&alias).unwrap();
        assert!(
            inj.inner
                .contains("\nreferences:\n    - https://a.example/y\n"),
            "{}",
            inj.inner
        );
        assert_eq!(
            source_of(&alias, &inj, "https://a.example/y", 0),
            "https://a.example/y"
        );
        // A block scalar: byte for byte.
        let block = with("references:\n  public:\n    1: https://a.example/z\n");
        let inj = assemble(&block).unwrap();
        assert_eq!(
            source_of(&block, &inj, "https://a.example/z", 0),
            "https://a.example/z"
        );
        // A value that is no string is written as deploy writes it, as text (the schema refuses
        // it, `string_type`); a `public` that is no mapping holds no reference.
        let number = with("references:\n  public:\n    1: 7\n");
        let inj = assemble(&number).unwrap();
        assert!(
            inj.inner.contains("\nreferences:\n    - \"7\"\n"),
            "{}",
            inj.inner
        );
        assert_eq!(source_of(&number, &inj, "7", 0), "7");
        let inj = assemble(&with("references:\n  public: [https://a.example/x]\n")).unwrap();
        assert!(!inj.inner.contains("references:"), "{}", inj.inner);
        // A metadata date in a flow mapping is its day, on the bytes that write it.
        let source = rule(BASIC).replace(
            "metadata:\n  uuid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e\n  author: Me\n",
            "metadata: {uuid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e, author: Me, created: 2026-01-01T10:00:00Z}\n",
        );
        let inj = assemble(&source).unwrap();
        assert!(
            inj.inner
                .starts_with("title: Whoami\nid: 0a52f0b5-4a1c-4d38-9d0f-7a3c0a6a1d2e\n"),
            "{}",
            inj.inner
        );
        assert!(
            inj.inner.contains("\nauthor: Me\ndate: \"2026-01-01\"\n"),
            "{}",
            inj.inner
        );
        assert_eq!(source_of(&source, &inj, "2026-01-01", 0), "2026-01-01");
    }

    #[test]
    fn tokens_stay_on_the_blocks_text() {
        let source = rule(&BASIC.replace("'\\whoami.exe'", "'*\\cmd.exe'"));
        let inj = assemble(&source).unwrap();
        // A star starts no plain scalar: the value is quoted, its backslash escaped.
        let quoted = "\"*\\\\cmd.exe\"";
        let at = inj.inner.find(quoted).unwrap();
        let token = |start: usize, end: usize| HighlightToken {
            span: ByteSpan::new(start, end),
            range: opentide_core::Range::point(0, 0),
            capture: "string".into(),
            token_type: 0,
        };
        let detection = inj.inner.find("detection").unwrap();
        let kept = tokens_on_assembled(
            &inj,
            vec![
                // The quoted string: from its first written byte, to its last.
                token(at, at + quoted.len()),
                // Deploy's own text, and the rule's own fields: dropped.
                token(0, 5),
                token(detection, detection + 9),
            ],
        );
        assert_eq!(kept.len(), 1);
        assert_eq!(
            &inj.inner[kept[0].span.start..kept[0].span.end],
            "*\\\\cmd.exe"
        );
        let span = remap_span(&inj, kept[0].span);
        assert_eq!(&source[span.start..span.end], "*\\cmd.exe");
    }

    /// The analysis of the block's query keeps the token of a value deploy quotes, on the
    /// value's own text: its first byte is the quote deploy writes, so the token as the engine
    /// gives it starts in no text of the block and would be dropped.
    #[test]
    fn the_analysis_keeps_a_quoted_values_token_on_the_blocks_text() {
        let source = rule(&BASIC.replace("'\\whoami.exe'", "'a: b'"));
        let queries = crate::tide::analyze_queries(&source, &[]);
        let texts: Vec<&str> = queries
            .iter()
            .flat_map(|query| &query.tokens)
            .map(|t| &source[t.span.start..t.span.end])
            .collect();
        assert_eq!(
            texts,
            [
                "process_creation",
                "windows",
                "selection",
                "Image",
                "endswith",
                "a: b",
                "ParentImage",
                "cmd.exe",
                "filter",
                "User",
                "SYSTEM",
                "selection",
                "and",
                "not",
                "filter",
                "admins"
            ]
        );
    }

    /// A fix on an assembled rule goes only over the very text it corrects: not over a value
    /// written with an escape, and not over the key a value without a place stands on (#4720).
    #[test]
    fn a_fix_is_offered_only_over_the_text_it_corrects() {
        use crate::tide::written_as_read;
        let source = rule(BASIC);
        let mut inj = crate::tide::extract_injections(&source).remove(0);
        let from = inj.inner.find("endswith").unwrap();
        let at = source.find("endswith").unwrap();
        let end = "endswith".len();
        let host = ByteSpan::new(at, at + end);
        assert!(written_as_read(&source, &inj, (from, from + end), host));
        // An insertion: before the first character, and after the last.
        assert!(written_as_read(
            &source,
            &inj,
            (from, from),
            ByteSpan::new(at, at)
        ));
        let last = (from + end, from + end);
        assert!(written_as_read(
            &source,
            &inj,
            last,
            ByteSpan::new(at + end, at + end)
        ));
        // Every byte on the block's key.
        let key = source.find("harfanglab").unwrap();
        inj.host_map = vec![key; inj.host_map.len()].into();
        let edit = remap_span(&inj, ByteSpan::new(from, from + end));
        assert!(!written_as_read(&source, &inj, (from, from + end), edit));
        assert!(!written_as_read(
            &source,
            &inj,
            (from, from),
            ByteSpan::new(key, key)
        ));
    }

    /// The Sigma engine reads each escape the assembled document holds as the character it is
    /// written for (#4354): the key that spells it by number is the same key.
    #[test]
    fn the_sigma_engine_reads_every_escape_written() {
        for c in ('\0'..='\u{2fff}')
            .chain('\u{fe00}'..='\u{ffff}')
            .chain('\u{1f600}'..='\u{1f610}')
        {
            let Some(escape) =
                opentide_schema::objects::platform::harfanglab::document::yaml_write::escape_of(c)
            else {
                continue;
            };
            let source = format!(
                "detection:\n  s:\n    \"a{escape}\": 1\n    \"a\\U{:08X}\": 2\n  condition: s\n",
                c as u32
            );
            assert!(opentide_sigma::parses(&source), "{c:?}");
            assert!(
                opentide_sigma::findings(&source, opentide_sigma::Dialect::HarfangLab)
                    .iter()
                    .any(|f| f.code == opentide_core::codes::SIGMA_DUPLICATE_KEY),
                "{c:?}"
            );
        }
    }
}
