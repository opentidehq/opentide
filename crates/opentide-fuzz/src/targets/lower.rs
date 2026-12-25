//! The lowerings (#5113): `opentide_lower` of every language of
//! [`LANGUAGES`], a query as a module of the detection MIR.
//!
//! One target, not one a language: the fourteen lowerings share the builders,
//! the session and the proved `seal`, and one `deep` slot of the night costs no
//! more than one language parser's, where fourteen would add some seven shards
//! of four cores. The first byte picks the language, so a corpus keeps what each
//! one needs.
//!
//! The input (format 1): the language, the mode, where the query runs and what
//! is chosen beside it, one byte each, then the text. In the generated mode
//! (mode not a multiple of four) the rest is what the language's generator
//! draws a query from. Else the text up to its first `\0` is the query, and each
//! later part is one definition that the query can name.
//!
//! What is held of every input: no panic; no stack exhaustion, on the stack the
//! crate's own tests give a lowering; no module that grows out of proportion to
//! the text (the time limit of a driver bounds the run); a query that lowers is
//! never given up on; its module reads back as itself; and the same text lowers
//! to the same module twice.

use std::sync::Arc;

use arbitrary::Unstructured;
use opentide_core::splunk_macros::{Macro, MacroWorkspace, Origin, Sharing, Tenant};
use opentide_falco::exceptions::{Exception, Item, Strs};
use opentide_lower::language::{self, Given, LANGUAGES, Runs};
use opentide_lower::session::{LeftOut, Lowered};
use opentide_lower::{sigma, spl};

use crate::Target;
use crate::generate::query;
use crate::input;
use crate::known;

/// The name of the target.
pub const NAME: &str = "lower";

/// The bytes in front of the text: the language, the mode, the place and the
/// choices.
pub const HEADER: usize = 4;

/// The most text a run lowers: the lowering is run twice and its module read
/// back, and an input of this size stays well within the time limit.
pub const MAX_TEXT: usize = 32 * 1024;

/// The most bytes of a module for an input of `len` bytes. A part of a module
/// writes its place and its options, so the module is many times its query, and
/// a definition is written out where it is called, up to the lowerings' own
/// limits. Past this the growth is not linear.
#[must_use]
pub const fn module_bound(len: usize) -> usize {
    MODULE_FIXED + MODULE_PER_BYTE * len
}

const MODULE_FIXED: usize = 4 << 20;
const MODULE_PER_BYTE: usize = 1024;

/// The stack of the browser's WASM module, which the crate's tests lower on. A
/// build with coverage, or for Windows, has larger frames.
#[cfg(not(any(coverage, windows)))]
const STACK: usize = 1 << 20;
#[cfg(any(coverage, windows))]
const STACK: usize = 8 << 20;

/// The target.
pub const TARGETS: &[Target] = &[Target {
    name: NAME,
    format: 1,
    run,
}];

/// The header of a saved input that is the text of a query in `language`, a
/// name of [`LANGUAGES`], with nothing beside it: what a corpus file is given in
/// front. None for another name.
#[must_use]
pub fn prefix(language: &str) -> Option<[u8; HEADER]> {
    let at = LANGUAGES.iter().position(|name| *name == language)?;
    Some([u8::try_from(at).ok()?, 0, 0, 0])
}

/// Where the corpora of each language of [`LANGUAGES`] are, under
/// `crates/testdata`, and whether a file's first line is its metadata tag.
#[must_use]
pub fn corpora() -> Vec<(&'static str, String, bool)> {
    let mut all = Vec::new();
    for language in LANGUAGES {
        let (tagged, external): (&str, &[&str]) = match *language {
            "powerquery" => ("s1ql-search", &[]),
            "kuery" => ("kuery", &["kuery-opensearch-dashboards"]),
            "lucene" => (
                "lucene",
                &["lucene", "lucene-carbon-black", "lucene-queryparser"],
            ),
            other => (other, &[other]),
        };
        all.push((*language, format!("corpus/{tagged}"), true));
        for directory in external {
            let path = format!("conformance/external/{directory}");
            all.push((*language, path, false));
        }
    }
    all
}

/// The platforms whose lowering differs for a language.
fn platforms(language: &str) -> &'static [&'static str] {
    match language {
        "kql" => &["sentinel", "microsoft_defender"],
        "lucene" => &["elastic", "carbon_black_cloud", "graylog"],
        "sigma" => &["", "harfanglab"],
        _ => &[""],
    }
}

/// A query the language's generator draws from the rest of the input, where
/// it has one.
fn generated(language: &str, platform: &str, u: &mut Unstructured<'_>) -> Option<String> {
    Some(match language {
        "kql" => query::kql::query(u),
        "spl" => query::spl::query(u),
        "esql" => query::esql::query(u, None),
        "eql" => query::eql::query(u),
        "kuery" => query::kuery::query(u),
        "lucene" => query::lucene::query(u, platform),
        "datadog" => query::datadog::query(u),
        "falco" => query::falco::query(u),
        "cql" => query::cql::query(u),
        "exabeam" => query::exabeam::query(u),
        "yaral" => query::yaral::query(u),
        _ => return None,
    })
}

/// An input, as the target reads it.
pub struct Input {
    /// The language, a name of [`LANGUAGES`].
    pub language: &'static str,
    platform: &'static str,
    runs: Runs,
    choices: u8,
    /// The query.
    pub query: String,
    /// The definitions beside it, one a part.
    pub parts: Vec<String>,
}

/// Reads an input: see the module's documentation.
#[must_use]
pub fn read(u: &mut Unstructured<'_>) -> Input {
    let mut header = [0u8; HEADER];
    for byte in &mut header {
        *byte = u.arbitrary().unwrap_or_default();
    }
    let [language, mode, place, choices] = header;
    let language = LANGUAGES
        .get(usize::from(language) % LANGUAGES.len())
        .copied()
        .unwrap_or("kql");
    let all = platforms(language);
    let platform = all
        .get(usize::from(place >> 1) % all.len())
        .copied()
        .unwrap_or_default();
    let runs = if place & 1 == 0 {
        Runs::Search
    } else {
        Runs::Rule
    };
    let drawn = (mode % 4 != 0)
        .then(|| generated(language, platform, u))
        .flatten();
    let text = drawn.unwrap_or_else(|| input::text(u).to_owned());
    let text = cut(&text);
    let mut split = text.split('\0');
    let query = split.next().unwrap_or_default().to_owned();
    Input {
        language,
        platform,
        runs,
        choices,
        query,
        parts: split.map(str::to_owned).collect(),
    }
}

/// `text` up to [`MAX_TEXT`] bytes of whole characters.
fn cut(text: &str) -> &str {
    let mut end = text.len().min(MAX_TEXT);
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    text.get(..end).unwrap_or_default()
}

/// What a lowering gave, to hold one run of it to another.
#[derive(Debug, PartialEq, Eq)]
pub struct Outcome {
    /// The module, as it writes itself.
    pub module: String,
    left_out: Vec<LeftOut>,
    gave_up: Option<String>,
}

impl From<Lowered> for Outcome {
    fn from(lowered: Lowered) -> Self {
        Self {
            module: lowered.module.write(),
            left_out: lowered.left_out,
            gave_up: lowered.gave_up,
        }
    }
}

/// A definition's name and body: what stands before and after its first `=`.
fn named(part: &str) -> (&str, &str) {
    part.split_once('=').unwrap_or((part, ""))
}

fn words(text: &str) -> Vec<String> {
    text.split(',').map(str::to_owned).collect()
}

impl Input {
    fn chosen<T: Copy + Default>(&self, shift: u32, of: &[T]) -> T {
        let at = usize::from(self.choices.rotate_right(shift)) % of.len().max(1);
        of.get(at).copied().unwrap_or_default()
    }

    /// The bytes of the query and its definitions.
    #[must_use]
    pub fn len(&self) -> usize {
        self.query.len() + self.parts.iter().map(String::len).sum::<usize>()
    }

    /// Whether there is neither a query nor a definition.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn given(&self) -> Given<'_> {
        let mut given = Given {
            platform: self.platform,
            runs: self.runs,
            ..Given::default()
        };
        given.reads = self.parts.iter().map(String::as_str).collect();
        given.elastic.indices = match self.choices % 4 {
            0 => Vec::new(),
            1 => vec!["logs-*".to_owned()],
            2 => vec![
                "logs-endpoint.events.*".to_owned(),
                "winlogbeat-*".to_owned(),
            ],
            _ => self.parts.clone(),
        };
        let field = |shift, name: &str| self.chosen(shift, &[false, true]).then(|| name.to_owned());
        given.elastic.category = field(2, "event.type");
        given.elastic.timestamp = field(3, "event.ingested");
        given.elastic.tiebreaker = field(4, "event.sequence");
        given.elastic.limit = self.chosen(5, &[None, None, Some(0), Some(1), Some(u32::MAX)]);
        match self.language {
            "cql" => {
                for part in &self.parts {
                    let (name, body) = named(part);
                    let searches = &mut given.cql.saved_searches;
                    searches.insert(name.to_owned(), body.to_owned());
                }
            }
            "falco" => self.falco(&mut given.falco),
            _ => {}
        }
        given
    }

    /// A part is a list (`name=[a,b]`), a condition appended to (`+…`), an
    /// exception (`!fields;comps;row;row`) or else a macro (`name=condition`).
    fn falco(&self, of: &mut opentide_lower::falco::Definitions) {
        if self.chosen(1, &[false, true]) {
            "k8s_audit".clone_into(&mut of.source);
        }
        of.default_rules = self.chosen(2, &[true, false]);
        of.complete = self.chosen(3, &[false, true]);
        for part in &self.parts {
            if let Some(rest) = part.strip_prefix('+') {
                of.appends_to = Some(rest.to_owned());
            } else if let Some(rest) = part.strip_prefix('!') {
                let mut all = rest.split(';');
                let strs = |text: Option<&str>| {
                    text.filter(|text| !text.is_empty()).map(|text| {
                        if text.contains(',') {
                            Strs::Many(words(text))
                        } else {
                            Strs::One(text.to_owned())
                        }
                    })
                };
                let fields = strs(all.next());
                let comps = strs(all.next());
                let tuple = matches!(fields, Some(Strs::Many(_)));
                let values = all
                    .map(|row| {
                        if tuple {
                            Item::List(words(row).into_iter().map(Item::Scalar).collect())
                        } else {
                            Item::Scalar(row.to_owned())
                        }
                    })
                    .collect();
                of.exceptions.push(Exception {
                    name: format!("e{}", of.exceptions.len()),
                    fields,
                    comps,
                    values,
                });
            } else {
                let (name, body) = named(part);
                let list = body.strip_prefix('[').and_then(|b| b.strip_suffix(']'));
                if let Some(items) = list {
                    of.lists.insert(name.to_owned(), words(items));
                } else {
                    of.macros.insert(name.to_owned(), body.to_owned());
                }
            }
        }
    }

    /// Each part is a macro, `name=definition` or `name(a,b)=definition`.
    fn macros(&self) -> MacroWorkspace {
        let macros: Vec<Macro> = self
            .parts
            .iter()
            .map(|part| {
                // The names of the arguments stand before the first `)=`.
                let (name, args, definition) = match part.split_once(")=") {
                    Some((head, body)) if head.contains('(') => {
                        let (name, args) = head.split_once('(').unwrap_or((head, ""));
                        (name, words(args), body)
                    }
                    _ => {
                        let (name, body) = named(part);
                        (name, Vec::new(), body)
                    }
                };
                Macro {
                    name: name.to_owned(),
                    args,
                    definition: definition.to_owned(),
                    iseval: false,
                    validation: String::new(),
                    description: String::new(),
                    app: None,
                    sharing: Sharing::Global,
                    tenants: vec!["one".to_owned()],
                    origin: Origin::File(0),
                }
            })
            .collect();
        MacroWorkspace {
            macros: Arc::from(macros),
            ..MacroWorkspace::default()
        }
    }

    /// The query, lowered once: none where it has no module.
    ///
    /// # Errors
    /// The lowering's own refusal, as text.
    pub fn lower(&self) -> Result<Outcome, String> {
        match self.language {
            "sigma" => {
                let files: Vec<(&str, &str)> = self
                    .parts
                    .iter()
                    .map(|part| ("other.yml", part.as_str()))
                    .collect();
                let context = sigma::Context {
                    dialect: opentide_sigma::Dialect::for_platform(self.platform),
                    files: &files,
                };
                sigma::lower(&self.query, &context)
                    .map(Outcome::from)
                    .map_err(|refused| format!("{refused:?}"))
            }
            "spl" => {
                let workspace = self.macros();
                let tenant = Tenant {
                    name: "one".to_owned(),
                    app: "search".to_owned(),
                };
                let context = spl::Context {
                    macros: (!self.parts.is_empty()).then_some(spl::Macros {
                        workspace: &workspace,
                        tenant: &tenant,
                        catalogue: &|_| Vec::new(),
                    }),
                    zone: self.chosen(
                        6,
                        &[
                            None,
                            Some("Europe/Paris"),
                            Some("UTC"),
                            Some("America/Havana"),
                            Some("nowhere"),
                        ],
                    ),
                };
                spl::lower(&self.query, &context)
                    .map(Outcome::from)
                    .map_err(|refused| format!("{refused:?}"))
            }
            language => language::lower(language, &self.query, &self.given())
                .map(Outcome::from)
                .map_err(|error| format!("{error:?}")),
        }
    }

    /// Everything the target holds of an input. What is wrong panics, but for a
    /// module out of proportion, which is returned: whether that is tolerated
    /// (`known.toml`) is known on the thread that runs the target alone.
    fn check(&self) -> Option<String> {
        let Self { language, .. } = self;
        let first = self.lower();
        assert!(
            first == self.lower(),
            "[lower_deterministic] {language}: the same query lowered another way"
        );
        let outcome = first.ok()?;
        assert!(
            outcome.gave_up.is_none(),
            "[lower_gave_up] {language}: {:?}",
            outcome.gave_up
        );
        if outcome.module.len() > module_bound(self.len()) {
            let (made, given) = (outcome.module.len(), self.len());
            let says =
                format!("[lower_size] {language}: a module of {made} bytes from {given} bytes");
            return Some(says);
        }
        match opentide_mir::read(&outcome.module) {
            Ok(back) => assert!(
                back.write() == outcome.module,
                "[lower_read_back] {language}: the module reads back as another"
            ),
            Err(problems) => panic!(
                "[lower_read_back] {language}: the module does not read back: {:?}",
                problems
                    .first()
                    .map(|one| (one.at, one.says, one.name.clone()))
            ),
        }
        None
    }
}

fn run(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let input = read(u);
    let grown = std::thread::scope(|scope| {
        let spawned = std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, || input.check());
        match spawned {
            Ok(thread) => match thread.join() {
                Ok(grown) => grown,
                Err(panic) => std::panic::resume_unwind(panic),
            },
            Err(error) => panic!("no thread for the lowering: {error}"),
        }
    });
    if let Some(says) = grown {
        known::fail("lower_size", &says);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::saved;

    #[test]
    fn a_corpus_file_is_read_as_a_query_of_its_language() {
        for language in LANGUAGES {
            let bytes = [&prefix(language).expect("a language")[..], b"a\0b"].concat();
            let read = read(&mut Unstructured::new(&bytes));
            assert_eq!(read.language, *language);
            assert_eq!((read.query.as_str(), read.parts.len()), ("a", 1));
        }
        assert_eq!(prefix("yara"), None);
    }

    /// A target that lowered nothing would hold nothing: of each language's
    /// corpora, this many at least have a module.
    #[test]
    fn the_corpora_of_every_language_have_modules() {
        let inputs = saved::inputs(NAME, None, &[]);
        let mut lowered = std::collections::BTreeMap::<&str, usize>::new();
        for input in inputs {
            let read = read(&mut Unstructured::new(&input.bytes));
            if read.lower().is_ok() {
                *lowered.entry(read.language).or_default() += 1;
            }
        }
        // About 80% of what each had when written.
        let least = [
            ("kql", 80),
            ("cql", 88),
            ("s1ql", 32),
            ("powerquery", 27),
            ("exabeam", 40),
            ("datadog", 20),
            ("yaral", 120),
            ("falco", 200),
            ("spl", 90),
            ("sigma", 89),
            ("esql", 70),
            ("eql", 31),
            ("kuery", 15),
            ("lucene", 50),
        ];
        assert_eq!(least.map(|(language, _)| language), *LANGUAGES);
        for (language, least) in least {
            let count = lowered.get(language).copied().unwrap_or_default();
            assert!(count >= least, "{language}: {count} modules: {lowered:?}");
        }
    }

    #[test]
    fn definitions_reach_the_languages_that_take_them() {
        for (language, query, definition, expected) in [
            ("cql", "$s()", "s=a=1", "\"via\""),
            ("falco", "m", "m=proc.name in (l)\0l=[cat,ls]", "cat"),
            ("spl", "`m(web)`", "m(host)=index=main h=$host$", "web"),
            (
                "sigma",
                "title: c\ncorrelation:\n  type: event_count\n  rules: [r]\n  group-by: [u]\n  timespan: 1m\n  condition:\n    gte: 2\n",
                "title: r\nname: r\nlogsource:\n  product: windows\ndetection:\n  s:\n    a: marker\n  condition: s\n",
                "marker",
            ),
        ] {
            let header = prefix(language).expect("a language");
            let bytes = [&header[..], query.as_bytes(), b"\0", definition.as_bytes()].concat();
            let read = read(&mut Unstructured::new(&bytes));
            let module = read
                .lower()
                .unwrap_or_else(|why| panic!("{language}: {why}"));
            assert!(
                module.module.contains(expected),
                "{language}: {}",
                module.module
            );
            assert_eq!(read.check(), None);
        }
    }
}
