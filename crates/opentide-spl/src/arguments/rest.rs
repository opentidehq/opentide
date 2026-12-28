//! The arguments of `join`, the lookups, `foreach`, `spath`, `tojson`, the `append` commands,
//! `convert` and `inputcsv` that Splunk 10.6.1 refuses (#5109): `spl_command_arguments`.
//!
//! These commands read words: what stands between blanks, commas and comments, outside of double
//! quotes. A word with a `=` outside of the quotes is an option, so `max = 1` is three words. The
//! rules are about words, whatever the tree makes of them.
//!
//! What is not known is never reported: a word that holds a macro, a `$token$` or a `<<FIELD>>`
//! may stand for anything, and so may a subsearch where the command takes a name.
//!
//! Verus: out of scope (rule 4): it reads a `rowan` tree, and a wrong rule is a wrong belief about
//! Splunk, which `scripts/engine/oracles/short.py` finds

use std::borrow::Cow;
use std::collections::BTreeSet;

use opentide_parse::rowan::{Language as _, NodeOrToken, TextRange, TextSize};

use super::{Finding, command_word, is_count, stars, templated};
use crate::check::quoted;
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode};

/// What the value of an option must be.
#[derive(Clone, Copy)]
enum Value {
    Boolean,
    /// Digits, which a `+` may lead.
    Whole,
    /// One of these, in any case.
    OneOf(&'static [&'static str]),
    /// One of these, as written.
    Exactly(&'static [&'static str]),
    Any,
}

/// The options of a command, each with the value it takes.
type Options = &'static [(&'static str, Value)];

const JOIN: Options = &[
    ("type", Value::OneOf(&["inner", "left", "outer"])),
    ("max", Value::Whole),
    ("overwrite", Value::Boolean),
    ("usetime", Value::Boolean),
    ("earlier", Value::Boolean),
    ("return_multivalue", Value::Boolean),
    ("strict", Value::Boolean),
    ("left", Value::Any),
    ("right", Value::Any),
];

const LOOKUP: Options = &[
    ("local", Value::Boolean),
    ("update", Value::Boolean),
    ("event_time_field", Value::Any),
];

const INPUTLOOKUP: Options = &[
    ("append", Value::Boolean),
    ("strict", Value::Boolean),
    ("start", Value::Whole),
    ("max", Value::Whole),
];

const INPUTCSV: Options = &[
    ("append", Value::Boolean),
    ("strict", Value::Boolean),
    ("start", Value::Whole),
    ("max", Value::Whole),
    ("dispatch", Value::Boolean),
    ("events", Value::Boolean),
];

const OUTPUTLOOKUP: Options = &[
    ("append", Value::Boolean),
    ("create_empty", Value::Boolean),
    ("createinapp", Value::Boolean),
    (
        "create_context",
        Value::Exactly(&["app", "user", "system", ""]),
    ),
    ("override_if_empty", Value::Boolean),
    ("key_field", Value::Any),
    ("allow_updates", Value::Boolean),
    ("max", Value::Whole),
    ("output_format", Value::Any),
];

const FOREACH: Options = &[
    (
        "mode",
        Value::OneOf(&["multifield", "multivalue", "json_array", "auto_collections"]),
    ),
    ("fieldstr", Value::Any),
    ("matchstr", Value::Any),
    ("matchseg1", Value::Any),
    ("matchseg2", Value::Any),
    ("matchseg3", Value::Any),
    ("itemstr", Value::Any),
    ("iterstr", Value::Any),
];

const SPATH: Options = &[
    ("input", Value::Any),
    ("output", Value::Any),
    ("path", Value::Any),
];

const TOJSON: Options = &[
    ("default_type", Value::Any),
    ("fill_null", Value::Boolean),
    ("include_internal", Value::Boolean),
    ("output_field", Value::Any),
];

/// The types `tojson` writes a field as: `auto(a)`.
const CASTS: &[&str] = &["auto", "bool", "json", "none", "num", "str"];

const APPEND: Options = &[
    ("extendtimerange", Value::Boolean),
    ("maxtime", Value::Whole),
    ("maxout", Value::Whole),
    ("timeout", Value::Whole),
    ("run_in_preview", Value::Boolean),
];

const APPENDCOLS: Options = &[
    ("override", Value::Boolean),
    ("extendtimerange", Value::Boolean),
    ("maxtime", Value::Whole),
    ("maxout", Value::Whole),
    ("timeout", Value::Whole),
    ("run_in_preview", Value::Boolean),
];

const APPENDPIPE: Options = &[("run_in_preview", Value::Boolean)];

const CONVERT: Options = &[("timeformat", Value::Any)];

/// The conversions of `convert`.
const CONVERSIONS: &[&str] = &[
    "auto", "ctime", "dur2sec", "memk", "mktime", "mstime", "none", "num", "rmcomma", "rmunit",
];

/// One word of a command.
struct Word<'a> {
    /// As written.
    text: Cow<'a, str>,
    range: TextRange,
    /// A subsearch, which is a word of its own.
    subsearch: bool,
    /// It holds a macro, a `$token$` or a `<<FIELD>>`.
    open: bool,
}

impl Word<'_> {
    /// The word without its double quotes.
    fn unquoted(&self) -> Cow<'_, str> {
        unquoted(&self.text)
    }

    /// The name and the value of a word with a `=` outside of its quotes.
    // unproved(pending #5394)
    fn option(&self) -> Option<(Cow<'_, str>, Cow<'_, str>)> {
        let (mut quoted, mut escaped) = (false, false);
        let at = self.text.bytes().position(|b| {
            quoted ^= b == b'"' && !escaped;
            escaped = quoted && b == b'\\' && !escaped;
            b == b'=' && !quoted
        })?;
        let (name, rest) = self.text.split_at(at);
        Some((unquoted(name), unquoted(rest.get(1..)?)))
    }
}

// unproved(pending #5394)
fn unquoted(text: &str) -> Cow<'_, str> {
    if text.contains('"') {
        Cow::Owned(text.chars().filter(|c| *c != '"').collect())
    } else {
        Cow::Borrowed(text)
    }
}

/// The words of a command, without the command's own. Read off the green tree, and not by
/// recursion: a call may be nested deep. A subsearch is not read.
// unproved(pending #5394)
fn words(node: &SyntaxNode) -> Vec<Word<'_>> {
    let mut words: Vec<Word<'_>> = Vec::new();
    // Whether the last word goes on.
    let mut glued = false;
    let mut children = node.green().children();
    let Some(head) = children.next() else {
        return words;
    };
    let mut at = node.text_range().start() + head.text_len();
    let mut open = vec![children];
    // How many of the nodes `open` holds are inside a macro.
    let mut in_macro = None;
    while let Some(children) = open.last_mut() {
        let Some(child) = children.next() else {
            open.pop();
            if in_macro.is_some_and(|depth| open.len() < depth) {
                in_macro = None;
            }
            continue;
        };
        match child {
            NodeOrToken::Node(inner) => {
                let kind = Lang::kind_from_raw(inner.kind());
                if kind == K::SUBSEARCH {
                    let range = TextRange::at(at, inner.text_len());
                    words.push(Word {
                        text: Cow::Borrowed(""),
                        range,
                        subsearch: true,
                        open: false,
                    });
                    glued = false;
                    at = range.end();
                } else {
                    open.push(inner.children());
                    if kind == K::MACRO_CALL {
                        in_macro = in_macro.or(Some(open.len()));
                    }
                }
            }
            NodeOrToken::Token(token) => {
                let end = at + TextSize::of(token.text());
                match Lang::kind_from_raw(token.kind()) {
                    K::WHITESPACE | K::COMMENT | K::COMMA => glued = false,
                    _ => {
                        match words.last_mut().filter(|_| glued) {
                            Some(word) => {
                                word.text.to_mut().push_str(token.text());
                                word.range = word.range.cover(TextRange::new(at, end));
                                word.open |= in_macro.is_some();
                            }
                            None => words.push(Word {
                                text: Cow::Borrowed(token.text()),
                                range: TextRange::new(at, end),
                                subsearch: false,
                                open: in_macro.is_some(),
                            }),
                        }
                        glued = true;
                    }
                }
                at = end;
            }
        }
    }
    // A macro in quotes or glued to a word is one too.
    for word in &mut words {
        word.open |= templated(&word.text) || word.text.contains('`');
    }
    words
}

/// The options of one command seen so far.
#[derive(Default)]
struct Seen(u32);

/// Where `name` stands in `options`, in any case.
// unproved(pending #5394)
fn known(options: Options, name: &str) -> Option<usize> {
    options
        .iter()
        .position(|(known, _)| name.eq_ignore_ascii_case(known))
}

impl Seen {
    /// What is wrong with the option at `at` of `options`: written twice, or a value of the wrong
    /// kind. A value that holds a macro or a `$token$` is not known.
    // unproved(pending #5394)
    fn check(
        &mut self,
        command: &str,
        options: Options,
        at: usize,
        value: &str,
        word: &Word<'_>,
    ) -> Option<Finding> {
        let (name, kind) = options.get(at)?;
        let bit = 1_u32.checked_shl(u32::try_from(at).ok()?)?;
        if self.0 & bit != 0 {
            let message = format!("write the option `{name}` once");
            return Some(Finding::new(message, word.range));
        }
        self.0 |= bit;
        if word.open {
            return None;
        }
        let one_of = |values: &[&str]| {
            let values: Vec<String> = values
                .iter()
                .filter(|v| !v.is_empty())
                .map(|v| format!("`{v}`"))
                .collect();
            values.join(", ")
        };
        let takes = match kind {
            Value::Boolean => (!["t", "f", "true", "false", "1", "0", "yes", "no"]
                .iter()
                .any(|b| value.eq_ignore_ascii_case(b)))
            .then(|| "be true or false".to_owned()),
            Value::Whole => (!is_count(value)).then(|| "be a whole number from 0".to_owned()),
            Value::OneOf(values) => (!values.iter().any(|v| value.eq_ignore_ascii_case(v)))
                .then(|| format!("be one of {}", one_of(values))),
            Value::Exactly(values) => (!values.contains(&value))
                .then(|| format!("be one of {}, in small letters", one_of(values))),
            Value::Any => None,
        }?;
        let message = if value.is_empty() {
            format!("`{name}` of `{command}` must {takes}: write the value right after the `=`")
        } else {
            format!(
                "`{name}` of `{command}` must {takes}, not `{}`",
                quoted(value)
            )
        };
        Some(Finding::new(message, word.range))
    }
}

/// Reports a word with a `=` apart from its name or value.
fn blank_at_equals(word: &Word<'_>) -> Finding {
    Finding::new(
        "write an option with no space beside its `=`: `name=value`".to_owned(),
        word.range,
    )
}

/// An option the command does not have.
// unproved(pending #5394)
fn no_option(command: &str, name: &str, word: &Word<'_>) -> Finding {
    let message = format!("`{command}` takes no option `{}`", quoted(name));
    Finding::new(message, word.range)
}

/// A comparison in the `where` of a `join`, at the word with its `=`: the left side is a field of
/// `left=`, the right one of `right=`. Blanks may stand around the `=`.
// unproved(pending #5394)
fn comparison(
    words: &[Word<'_>],
    at: usize,
    name: &str,
    value: &str,
    (left, right): (&str, &str),
) -> Option<Finding> {
    let word = words.get(at)?;
    // `!=` and `<=` with a blank before them are reported as they are.
    if !name.is_empty() && name.bytes().all(|b| matches!(b, b'!' | b'<' | b'>')) {
        return None;
    }
    let before = name
        .is_empty()
        .then(|| at.checked_sub(1).and_then(|i| words.get(i)))
        .flatten();
    // `L.a =R.a` and `L.a = R.a`; not `L.a= R.a`.
    let after = (name.is_empty() && value.trim_start_matches('=').is_empty())
        .then(|| words.get(at + 1))
        .flatten();
    let open =
        word.open || before.is_some_and(|w| w.open) || after.is_some_and(|w| w.open || w.subsearch);
    if open || templated(left) || templated(right) {
        return None;
    }
    let a = before.map_or(Cow::Borrowed(name), Word::unquoted);
    let b = after.map_or(Cow::Borrowed(value.trim_start_matches('=')), Word::unquoted);
    let of = |side: &str, alias: &str| {
        side.strip_prefix(alias)
            .is_some_and(|rest| rest.starts_with(['.', '!', '<', '>']))
    };
    if of(&a, left) && of(&b, right) {
        return None;
    }
    let range = [before, after]
        .into_iter()
        .flatten()
        .fold(word.range, |range, w| range.cover(w.range));
    let message = format!(
        "`where` of `join` compares a field of each side, as in `{0}.a={1}.a`, not `{2}={3}`",
        quoted(left),
        quoted(right),
        quoted(&a),
        quoted(&b)
    );
    Some(Finding::new(message, range))
}

/// Whether Splunk reads `value` as true.
// unproved(pending #5394)
fn is_true(value: &str) -> bool {
    ["t", "true", "1", "yes"]
        .iter()
        .any(|t| value.eq_ignore_ascii_case(t))
}

/// `join`: its options, `left=` with `right=`, and what `where` compares.
// unproved(pending #5394)
fn join(node: &SyntaxNode) -> Option<Finding> {
    let words = words(node);
    let unknown_words = words.iter().any(|w| w.open);
    // The first of each: a second one is reported as such.
    let alias = |side: &str| {
        words
            .iter()
            .filter(|w| !w.subsearch)
            .filter_map(Word::option)
            .find(|(name, _)| name.eq_ignore_ascii_case(side))
            .map(|(_, value)| value)
            .filter(|value| !value.is_empty())
    };
    let (left, right) = (alias("left"), alias("right"));
    let aliases = left.as_deref().zip(right.as_deref());
    let mut seen = Seen::default();
    // Whether a field was listed, whether `where` follows with none before it, and whether a macro
    // may have changed what follows.
    let (mut field, mut compares, mut macros) = (false, false, false);
    let (mut earlier, mut timed) = (None, false);
    for (index, word) in words.iter().enumerate().filter(|(_, w)| !w.subsearch) {
        let Some((name, value)) = word.option() else {
            if word.open {
                macros = true;
            } else if !field && word.text.eq_ignore_ascii_case("where") {
                compares = true;
            } else if !compares {
                field = true;
            }
            continue;
        };
        if let Some(at) = known(JOIN, &name) {
            if name.eq_ignore_ascii_case("earlier") {
                earlier = Some(word);
            }
            timed |= name.eq_ignore_ascii_case("usetime") && (word.open || is_true(&value));
            if let Some(found) = seen.check("join", JOIN, at, &value, word) {
                return Some(found);
            }
        } else if macros || templated(&name) {
        } else if compares && let Some(sides) = aliases {
            if let Some(found) = comparison(&words, index, &name, &value, sides) {
                return Some(found);
            }
        } else if name.is_empty() {
            return Some(blank_at_equals(word));
        } else if compares {
            let message = "`where` of `join` needs `left=` and `right=`, as in `join left=L right=R where L.a=R.a`";
            return Some(Finding::new(message.to_owned(), word.range));
        } else {
            return Some(no_option("join", &name, word));
        }
    }
    if unknown_words {
        return None;
    }
    if left.is_some() != right.is_some() {
        let written = words.iter().find(|w| {
            w.option().is_some_and(|(name, value)| {
                !value.is_empty()
                    && (name.eq_ignore_ascii_case("left") || name.eq_ignore_ascii_case("right"))
            })
        })?;
        let message = "`join` takes `left=` and `right=` together".to_owned();
        return Some(Finding::new(message, written.range));
    }
    earlier.filter(|_| !timed).map(|word| {
        let message = "`join` takes `earlier=` with `usetime=t` only".to_owned();
        Finding::new(message, word.range)
    })
}

/// `lookup`: its own options. Any other `name=value` is a field.
// unproved(pending #5394)
fn lookup(node: &SyntaxNode) -> Option<Finding> {
    // Hardly any `lookup` has an option: no words are read for the others.
    let has_option = node
        .green()
        .children()
        .any(|c| Lang::kind_from_raw(c.kind()) == K::COMMAND_OPTION);
    if !has_option {
        return None;
    }
    let mut seen = Seen::default();
    words(node).iter().find_map(|word| {
        let (name, value) = word.option()?;
        seen.check("lookup", LOOKUP, known(LOOKUP, &name)?, &value, word)
    })
}

/// `inputlookup`, `inputcsv` and `outputlookup`: their options, the one file or table they name,
/// and what `where` is left with.
// unproved(pending #5394)
fn table(node: &SyntaxNode, command: &str, options: Options) -> Option<Finding> {
    let words = words(node);
    let reads = command != "outputlookup";
    let open = words.iter().any(|w| w.open || w.subsearch);
    let mut seen = Seen::default();
    let (mut named, mut appends, mut macros) = (false, false, false);
    // The `where`, whether it stands where the table does, whether it has a term left, and the
    // first option in it.
    let (mut filter, mut unnamed, mut terms, mut own) = (None, false, false, None);
    let no_table = |word: &Word<'_>| {
        let message = format!("`{command}` needs the name of its table or file before `where`");
        Finding::new(message, word.range)
    };
    for word in &words {
        if word.subsearch {
            macros = true;
            continue;
        }
        if let Some((name, value)) = word.option() {
            if let Some(at) = known(options, &name) {
                appends |= name.eq_ignore_ascii_case("append") && (word.open || is_true(&value));
                if filter.is_some() {
                    own.get_or_insert(word);
                }
                if let Some(found) = seen.check(command, options, at, &value, word) {
                    return Some(found);
                }
            } else if macros || word.open {
            } else if unnamed {
                return Some(no_table(word));
            } else if filter.is_some() {
                terms = true;
            } else if name.is_empty() {
                return Some(blank_at_equals(word));
            } else {
                return Some(no_option(command, &name, word));
            }
        } else if word.open {
            macros = true;
        } else if reads && filter.is_none() && word.text.eq_ignore_ascii_case("where") {
            filter = Some(word);
            unnamed = !named;
        } else if filter.is_some() {
            if unnamed && !macros {
                return Some(no_table(word));
            }
            terms |= !matches!(&*word.text, "AND" | "OR" | "NOT");
        } else if !named {
            named = true;
        } else if !macros {
            let message = format!(
                "`{command}` takes one table or file, and `{}` is one more",
                quoted(&word.text)
            );
            return Some(Finding::new(message, word.range));
        }
    }
    if open || !reads {
        return None;
    }
    // Two `NOT`s are left standing by themselves, which Splunk takes.
    if !unnamed
        && !terms
        && words.iter().filter(|w| w.text == "NOT").count() < 2
        && let Some((filter, own)) = filter.zip(own)
    {
        let message = format!(
            "`{command}` takes `{}` for its own option, which leaves `where` with nothing",
            quoted(&own.text)
        );
        return Some(Finding::new(message, filter.range.cover(own.range)));
    }
    if command == "inputcsv" && !named && !words.is_empty() {
        let message = "`inputcsv` needs the name of a file".to_owned();
        return Some(Finding::new(message, node.text_range()));
    }
    (!appends && follows_a_command(node)).then(|| {
        let message = format!(
            "`{command}` starts a search; after another command, write `{command} append=t`"
        );
        let head = node
            .first_child_or_token()
            .map_or_else(|| node.text_range(), |head| head.text_range());
        Finding::new(message, head)
    })
}

/// Whether a command stands before `node` in the search itself. Splunk does not look in a
/// subsearch, and what a macro or a `$token$` alone stands for is not known.
// unproved(pending #5394)
fn follows_a_command(node: &SyntaxNode) -> bool {
    let top = node
        .parent()
        .and_then(|pipeline| pipeline.parent())
        .is_none_or(|outer| outer.kind() != K::SUBSEARCH);
    let unknown = |before: &SyntaxNode| match before.kind() {
        K::MACRO_CALL => true,
        K::BARE_SEARCH => before
            .children()
            .all(|term| term.kind() == K::MACRO_CALL || templated(&term.text().to_string())),
        _ => false,
    };
    top && std::iter::successors(node.prev_sibling(), SyntaxNode::prev_sibling)
        .any(|before| !unknown(&before))
}

/// `foreach`: its own options, one field for the modes that read a list, and `itemstr=` and
/// `iterstr=` with such a mode only. Any other word is a field, `a=b` too.
// unproved(pending #5394)
fn foreach(node: &SyntaxNode) -> Option<Finding> {
    let words = words(node);
    let open = words.iter().any(|w| w.open);
    let mut seen = Seen::default();
    let mut fields = Vec::new();
    // Whether the mode reads one field; none where a macro or a `$token$` gives it.
    let (mut mode, mut item) = (None, None);
    for word in words.iter().filter(|w| !w.subsearch) {
        let option = word
            .option()
            .and_then(|(name, value)| Some((known(FOREACH, &name)?, name, value)));
        let Some((at, name, value)) = option else {
            if !word.open {
                fields.push(word);
            }
            continue;
        };
        if let Some(found) = seen.check("foreach", FOREACH, at, &value, word) {
            return Some(found);
        }
        if name.eq_ignore_ascii_case("mode") {
            mode = Some((!word.open).then(|| !value.eq_ignore_ascii_case("multifield")));
        } else if name.eq_ignore_ascii_case("itemstr") || name.eq_ignore_ascii_case("iterstr") {
            item = item.or(Some((word, at)));
        }
    }
    if mode == Some(Some(true))
        && let Some(second) = fields.get(1)
    {
        let message = format!(
            "this `mode` of `foreach` reads one field, and `{}` is one more",
            quoted(&second.text)
        );
        return Some(Finding::new(message, second.range));
    }
    let without_a_mode = match mode {
        None => !open,
        Some(one) => one == Some(false),
    };
    item.filter(|_| without_a_mode).and_then(|(word, at)| {
        let (name, _) = FOREACH.get(at)?;
        let message = format!(
            "`foreach` takes `{name}=` with `mode=multivalue`, `json_array` or `auto_collections` only"
        );
        Some(Finding::new(message, word.range))
    })
}

/// `spath`: one path, a word or `path=`, which `output=` needs. An option it does not have is a
/// path too.
// unproved(pending #5394)
fn spath(node: &SyntaxNode) -> Option<Finding> {
    let words = words(node);
    let open = words.iter().any(|w| w.open || w.subsearch);
    let mut seen = Seen::default();
    // The path and whether it is empty, the `output=` with a name, and whether a blank may stand
    // beside a `=`.
    let (mut path, mut output, mut apart) = (None, None, false);
    for word in words.iter().filter(|w| !w.subsearch) {
        apart |= word.text.starts_with('=') || word.text.ends_with('=');
        let empty = if let Some((name, value)) = word.option()
            && let Some(at) = known(SPATH, &name)
        {
            if let Some(found) = seen.check("spath", SPATH, at, &value, word) {
                return Some(found);
            }
            if name.eq_ignore_ascii_case("output") && !value.is_empty() {
                output = Some(word);
            }
            if !name.eq_ignore_ascii_case("path") {
                continue;
            }
            value.is_empty()
        } else if word.open {
            continue;
        } else {
            word.unquoted().is_empty()
        };
        if path.is_some() {
            if apart {
                return Some(blank_at_equals(word));
            }
            let message = format!(
                "`spath` reads one path, and `{}` is one more",
                quoted(&word.text)
            );
            return Some(Finding::new(message, word.range));
        }
        path = Some(empty);
    }
    output
        .filter(|_| !open && path.is_none_or(|empty| empty))
        .map(|word| {
            let message = "`spath` with `output=` needs the path to read: add `path=...`";
            Finding::new(message.to_owned(), word.range)
        })
}

/// `tojson`: its own options, and each field once. `auto(a)` is one word, which a blank or a
/// comma cuts. Any other `name=value` is refused where fields are listed.
// unproved(pending #5394)
fn tojson(node: &SyntaxNode) -> Option<Finding> {
    let words = words(node);
    let mut seen = Seen::default();
    let mut fields: BTreeSet<Cow<'_, str>> = BTreeSet::new();
    let mut unknown = None;
    for word in words.iter().filter(|w| !w.subsearch) {
        if let Some((name, value)) = word.option()
            && !name.contains('(')
        {
            if let Some(at) = known(TOJSON, &name) {
                if let Some(found) = seen.check("tojson", TOJSON, at, &value, word) {
                    return Some(found);
                }
            } else if !word.open {
                unknown = unknown.or(Some(word));
            }
            continue;
        }
        if word.open {
            continue;
        }
        let text = word.unquoted();
        if text.contains('(') && !text.ends_with(')') {
            let message = format!(
                "write `type(field)` with no space or comma inside the parentheses and nothing after them, not `{}`",
                quoted(&word.text)
            );
            return Some(Finding::new(message, word.range));
        }
        // In quotes, and under any other name, the whole word is the field's name.
        let typed = text.split_once('(').filter(|(kind, _)| {
            !word.text.starts_with('"') && CASTS.iter().any(|c| kind.eq_ignore_ascii_case(c))
        });
        let field = match typed {
            Some((_, of)) => Cow::Owned(of.strip_suffix(')').unwrap_or(of).to_owned()),
            None => text,
        };
        if let Some(field) = fields.replace(field) {
            let message = format!("`tojson` has the field `{}` twice", quoted(&field));
            return Some(Finding::new(message, word.range));
        }
    }
    let word = unknown.filter(|_| !fields.is_empty())?;
    let (name, value) = word.option()?;
    Some(if name.is_empty() || value.is_empty() {
        blank_at_equals(word)
    } else {
        no_option("tojson", &name, word)
    })
}

/// `append`, `appendcols` and `appendpipe`: their options, then a subsearch, which is last.
// unproved(pending #5394)
fn appended(node: &SyntaxNode, command: &str, options: Options) -> Option<Finding> {
    let words = words(node);
    let mut seen = Seen::default();
    for (index, word) in words.iter().enumerate().filter(|(_, w)| !w.subsearch) {
        let option = word.option();
        if let Some((name, value)) = &option
            && let Some(at) = known(options, name)
        {
            if let Some(found) = seen.check(command, options, at, value, word) {
                return Some(found);
            }
            continue;
        }
        // It may stand for anything, a `[` too.
        if word.open {
            return None;
        }
        let apart = word.text.starts_with('=')
            || words
                .get(index + 1)
                .is_some_and(|next| next.text.starts_with('='));
        if apart {
            return Some(blank_at_equals(word));
        }
        if let Some((name, _)) = option {
            return Some(no_option(command, &name, word));
        }
        let message = format!(
            "`{command}` takes its options and then a subsearch, not `{}`",
            quoted(&word.text)
        );
        return Some(Finding::new(message, word.range));
    }
    let last = words.last()?;
    (!last.subsearch && !words.iter().any(|w| w.open)).then(|| {
        let message = format!("write the subsearch of `{command}` last: `{command} [search ...]`");
        Finding::new(message, last.range)
    })
}

/// `convert`: conversions, each a word `type(field)`, with `as` and a name after any of them. A type
/// alone is of every field (`*`).
// unproved(pending #5394)
fn convert(node: &SyntaxNode) -> Option<Finding> {
    let words = words(node);
    let mut seen = Seen::default();
    let mut fields: BTreeSet<String> = BTreeSet::new();
    // The wildcards of the conversion just read, and of the one whose `as` waits for its name;
    // none where a macro or a `$token$` gives the field.
    let (mut read, mut wanted) = (None, None);
    for (index, word) in words.iter().enumerate() {
        if word.subsearch {
            return None;
        }
        let text = word.unquoted();
        if let Some((as_word, from)) = wanted.take() {
            if !word.open
                && let Some(from) = from
                && from != stars(&text)
            {
                let message = format!(
                    "the new name after `as` needs as many wildcards (`*`) as its field, which `{}` has not",
                    quoted(&text)
                );
                return Some(Finding::new(message, word.range.cover(as_word)));
            }
            continue;
        }
        let kind_of = |kind: &str| CONVERSIONS.iter().any(|c| kind.eq_ignore_ascii_case(c));
        if text.eq_ignore_ascii_case("as") {
            let Some(from) = read.take() else {
                let message = "write `as` right after a conversion: `ctime(field) as name`";
                return Some(Finding::new(message.to_owned(), word.range));
            };
            wanted = Some((word.range, from));
            continue;
        }
        if let Some((name, value)) = word.option()
            && !name.contains('(')
        {
            if let Some(at) = known(CONVERT, &name) {
                if let Some(found) = seen.check("convert", CONVERT, at, &value, word) {
                    return Some(found);
                }
            } else if templated(&name) {
                return None;
            } else if name.is_empty() || value.is_empty() {
                return Some(blank_at_equals(word));
            } else {
                return Some(no_option("convert", &name, word));
            }
            read = None;
            continue;
        }
        if word.open {
            // `ctime($field$)`: the conversion is written, its field is not.
            let written = text
                .split_once('(')
                .is_some_and(|(kind, rest)| kind_of(kind) && rest.ends_with(')'));
            if !written {
                return None;
            }
            read = Some(None);
            continue;
        }
        let (kind, field) = match text.split_once('(') {
            Some((kind, rest)) => (kind, rest.strip_suffix(')')),
            None => (&*text, Some("*")),
        };
        let Some(field) = field.filter(|_| kind_of(kind)) else {
            let apart = words
                .get(index + 1)
                .is_some_and(|next| next.text.starts_with('='));
            if apart {
                return Some(blank_at_equals(word));
            }
            let message = if text.starts_with('(') {
                "write the conversion with no space before the `(`: `ctime(field)`".to_owned()
            } else if kind_of(kind) {
                format!(
                    "write `type(field)` with no space or comma inside the parentheses and nothing after them, not `{}`",
                    quoted(&word.text)
                )
            } else {
                format!(
                    "`convert` takes conversions such as `ctime(field)` or `num(field)`, not `{}`",
                    quoted(&word.text)
                )
            };
            return Some(Finding::new(message, word.range));
        };
        let field = if field.is_empty() { "*" } else { field };
        if !fields.insert(field.to_owned()) {
            let message = format!("`convert` converts `{}` twice", quoted(field));
            return Some(Finding::new(message, word.range));
        }
        read = Some(Some(stars(field)));
    }
    wanted.map(|(range, _)| {
        let message = "`convert` has no name after `as`".to_owned();
        Finding::new(message, range)
    })
}

/// What Splunk refuses of one of this module's commands.
// unproved(pending #5394)
pub(super) fn check(node: &SyntaxNode) -> Option<Finding> {
    match node.kind() {
        K::JOIN_COMMAND => join(node),
        K::LOOKUP_COMMAND => lookup(node),
        K::INPUTLOOKUP_COMMAND => table(node, "inputlookup", INPUTLOOKUP),
        K::OUTPUTLOOKUP_COMMAND => table(node, "outputlookup", OUTPUTLOOKUP),
        K::FOREACH_COMMAND => foreach(node),
        K::SPATH_COMMAND => spath(node),
        K::TOJSON_COMMAND => tojson(node),
        K::CATALOG_COMMAND => match &*command_word(node) {
            "append" => appended(node, "append", APPEND),
            "appendcols" => appended(node, "appendcols", APPENDCOLS),
            "appendpipe" => appended(node, "appendpipe", APPENDPIPE),
            "convert" => convert(node),
            "inputcsv" => table(node, "inputcsv", INPUTCSV),
            _ => None,
        },
        _ => None,
    }
}
