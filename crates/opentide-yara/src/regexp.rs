//! YARA regular expressions as YARA-X reads them, from libyara's grammar
//! (`re_lexer.l`, `re_grammar.y`) with YARA-X's stricter rules. Errors are
//! what libyara refuses, and `refused` what only YARA-X refuses (an unknown
//! escape such as `\R`, a `{` that does not start a repetition): both are
//! `yara_regexp`. `yara_x_only` is what YARA-X takes and libyara does not
//! (`(?` groups, an empty first alternative), the portability check's.
//! The same pass collects the literal bytes every match must contain, for
//! the atom quality behind `yara_slow_pattern`.

use vstd::prelude::*;

/// The value of hex digit `b`: `None` for any byte but `0`-`9`, `a`-`f` and
/// `A`-`F`.
#[verus_spec(r => ensures r == opentide_spec::hex_digit(b))]
fn hex_digit(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// The byte a `\x` escape at `pos` (just past the `x`) stands for: the two
/// bytes there as hex digits, `16·h1 + h2`; `None` unless both are there and
/// both are hex digits. `u8::from_str_radix` also takes a sign, and read
/// `\x+F` as 15 (#2592).
#[verus_spec(r =>
    ensures
        r == (if pos + 2 <= src@.len() {
            opentide_spec::hex_pair(src@[pos as int], src@[pos + 1])
        } else {
            None
        }),
)]
fn hex_escape(src: &[u8], pos: usize) -> Option<u8> {
    if pos >= src.len() || src.len() - pos < 2 {
        return None;
    }
    match (hex_digit(src[pos]), hex_digit(src[pos + 1])) {
        (Some(x), Some(y)) => Some(x * 16 + y),
        _ => None,
    }
}

/// [`body_byte`], at run time.
#[verus_spec(r => ensures r == body_byte(c))]
fn is_body_byte(c: u8) -> bool {
    matches!(
        c,
        b'0'..=b'9'
            | b','
            | b' '
            | b'-'
            | b'a'
            | b'd'
            | b'e'
            | b'f'
            | b'h'
            | b'l'
            | b'n'
            | b'r'
            | b's'
            | b't'
    )
}

/// The `}` of the brace body that starts at `from` (just after a `{`), as
/// `brace_ref`, and the bytes the scan read: the body bytes and the byte it
/// stopped at. A body byte is never a `{`, so the scans from two `{` read
/// disjoint runs, and a text's brace scans read each byte a bounded number
/// of times (#2948). Before, a scan read to the next `}` whatever came
/// first, so `{{{{…` read the rest of the text from every `{`. A body that
/// holds another byte is one neither reading takes, so the answers are the
/// same.
#[verus_spec(r =>
    requires
        from <= b@.len(),
    ensures
        opt(r.0) == brace_ref(b@, from as int),
        r.0 matches Some(c) ==> from <= c < b@.len() && b@[c as int] == 0x7Du8 && r.1 == c - from
            + 1,
        r.1 <= b@.len() - from + 1,
        forall|k: int| from <= k < from + r.1 - 1 ==> #[trigger] body_byte(b@[k]),
)]
fn brace_close(b: &[u8], from: usize) -> (Option<usize>, usize) {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= b@.len(),
            brace_ref(b@, i as int) == brace_ref(b@, from as int),
            forall|k: int| from <= k < i ==> #[trigger] body_byte(b@[k]),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let c = b[i];
        if c == b'}' {
            return (Some(i), i - from + 1);
        }
        if !is_body_byte(c) {
            return (None, i - from + 1);
        }
        i += 1;
    }
    (None, i - from)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `c` can stand in the body of a `{…}` that either reading of a
/// brace takes (#2948): a digit, `,` and a space (a repetition's bounds, with
/// YARA-X's blanks), or a letter or `-` of `start`, `end`, `start-half` and
/// `end-half` (YARA-X's `\b{…}`). A `{` is none.
pub open spec fn body_byte(c: u8) -> bool {
    (0x30u8 <= c && c <= 0x39u8) || c == 0x2Cu8 || c == 0x20u8 || c == 0x2Du8 || c == 0x61u8 || c
        == 0x64u8 || c == 0x65u8 || c == 0x66u8 || c == 0x68u8 || c == 0x6Cu8 || c == 0x6Eu8 || c
        == 0x72u8 || c == 0x73u8 || c == 0x74u8
}

/// The `}` that closes a brace body from `i`: the first `}` at or after `i`
/// when only body bytes come before it; none when a byte that is neither, or
/// the end, comes first.
pub open spec fn brace_ref(b: Seq<u8>, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        None
    } else if b[i] == 0x7Du8 {
        Some(i)
    } else if body_byte(b[i]) {
        brace_ref(b, i + 1)
    } else {
        None
    }
}

/// An index the scans return, as an `int`.
pub open spec fn opt(r: Option<usize>) -> Option<int> {
    match r {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// Two brace scans read disjoint runs (#2948): a scan from `from` reads only
/// body bytes before the byte it stops at, and the `{` before a later start
/// `next` is none, so the scan stops at that `{` at the latest. With a fixed
/// number of scans per `{`, the brace scans of a text read each byte a
/// fixed number of times.
pub proof fn lemma_brace_runs_disjoint(b: Seq<u8>, from: int, read: int, next: int)
    requires
        0 <= from < next <= b.len(),
        b[next - 1] == 0x7Bu8,
        forall|k: int| from <= k < from + read - 1 ==> #[trigger] body_byte(b[k]),
    ensures
        from + read - 1 <= next - 1,
{
    if from + read - 1 > next - 1 {
        assert(body_byte(b[next - 1]));
    }
}

} // verus!

#[cfg(test)]
thread_local! {
    /// The bytes the `{` scans looked at on this thread (the tests' count, #2948).
    static BRACE_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Whether the `{` scans read as they did before #2948 (the first `}`
    /// after the `{`), for the differential test.
    static BRACE_AS_BEFORE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// libyara's `RE_MAX_RANGE` (`INT16_MAX`).
const RE_MAX_RANGE: u32 = 32767;

/// The deepest group nesting YARA-X could take. Its regexp parser
/// (`regex-syntax`, nest limit 250) also counts repetitions, alternations
/// and concatenations as levels, so 250 bare groups around one byte are the
/// most it takes; any deeper group is refused. The bound also keeps the
/// recursive descent here off the end of a small stack (#1405 review).
const MAX_GROUP_DEPTH: usize = 250;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// Byte offsets into the pattern text (between the slashes). An error
    /// (`Check::errors`) at one byte ends where it starts, as the empty
    /// regexp's does: its reader shows at least the byte at `start`
    /// (`Checker::regexp_findings`).
    pub start: usize,
    pub end: usize,
    pub message: String,
}

#[derive(Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts about one regexp, each read on its own"
)]
pub struct Check {
    pub errors: Vec<Finding>,
    pub refused: Vec<Finding>,
    pub yara_x_only: Vec<Finding>,
    /// The literal bytes matches contain, for atom quality.
    pub atoms: Atoms,
    /// A greedy quantifier (`*`, `+`, `?`, `{n,m}`) and a lazy one (`*?`):
    /// libyara refuses both in one string's regexp.
    pub greedy: bool,
    pub lazy: bool,
    /// `.*`, `.+` or `.{n,}`: libyara warns that it may slow scanning down.
    pub unbounded_dot: bool,
    /// The regexp can match the empty string (`a?`, `(a|)`, `\b`): YARA-X
    /// refuses it (E014), libyara compiles it.
    pub can_match_empty: bool,
    /// The regexp starts with an unbounded `.` (`.*foo`, `(a|.*)foo`):
    /// under `/s` YARA-X refuses it as an arbitrary prefix (E045). A
    /// top-level alternation (`.*foo|bar`) is not one.
    pub leading_unbounded_dot: bool,
}

/// What a parsed (sub)expression is, beyond its atoms.
#[derive(Clone, PartialEq, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts about one subexpression, each read on its own"
)]
struct Node {
    atoms: Atoms,
    nullable: bool,
    /// Nothing but an unbounded `.` (`.*`, `(.+?)`).
    dot_only: bool,
    /// Some alternative is nothing but an unbounded `.`.
    some_branch_dot_only: bool,
    /// One alternative that starts with an unbounded `.`.
    starts_dot: bool,
    /// One alternative of nothing but `.` items (`.`, `.{3}`, `(.)`).
    all_dots: bool,
}

/// Where libyara can take atoms from: a run of literal bytes, a sequence
/// (any one of its parts will do), or an alternative (every branch needs
/// its own atom, so the weakest branch decides).
#[derive(Debug, Clone, PartialEq, Default)]
pub enum Atoms {
    #[default]
    None,
    Run(Vec<u8>),
    Seq(Vec<Atoms>),
    Alt(Vec<Atoms>),
}

impl Atoms {
    /// The best atom quality, given a scorer for one run; `None` when some
    /// required branch has no literal at all.
    pub fn best(&self, score: &dyn Fn(&[u8]) -> Option<i32>) -> Option<i32> {
        match self {
            Atoms::None => None,
            Atoms::Run(bytes) => score(bytes),
            Atoms::Seq(parts) => parts.iter().filter_map(|p| p.best(score)).max(),
            Atoms::Alt(branches) => branches
                .iter()
                .map(|b| b.best(score))
                .collect::<Option<Vec<_>>>()
                .and_then(|qs| qs.into_iter().min()),
        }
    }
}

/// An item of a concatenation: a literal byte or something else.
#[derive(Clone, PartialEq)]
enum Item {
    Byte(u8),
    /// A parenthesised group, with its own alternatives.
    Group(Node),
    /// `.`
    Dot,
    /// `^`, `$`, `\b`, `\B`: they match no byte.
    Assertion,
    Other,
}

struct Parser<'a> {
    src: &'a [u8],
    pos: usize,
    check: Check,
    /// After a `(?u` flag: YARA-X refuses a word boundary in Unicode mode.
    unicode: bool,
    /// The capture group names so far: YARA-X refuses one twice.
    names: std::collections::BTreeSet<Vec<u8>>,
}

/// Check the source of a regexp (the text between the slashes).
pub fn check(src: &str) -> Check {
    let mut p = Parser {
        src: src.as_bytes(),
        pos: 0,
        check: Check::default(),
        unicode: false,
        names: std::collections::BTreeSet::new(),
    };
    if src.is_empty() {
        p.error(0, 0, "empty regular expression");
        return p.check;
    }
    let node = p.alternation(0);
    p.check.atoms = node.atoms;
    // A parse that stopped at an error says nothing about the rest.
    let clean = p.check.errors.is_empty();
    p.check.can_match_empty = clean && node.nullable;
    p.check.leading_unbounded_dot = clean && node.starts_dot;
    p.check
}

impl Parser<'_> {
    fn error(&mut self, start: usize, end: usize, message: &str) {
        self.check.errors.push(Finding {
            start,
            end,
            message: message.to_string(),
        });
    }

    fn yara_x_only(&mut self, start: usize, end: usize, message: &str) {
        self.check.yara_x_only.push(Finding {
            start,
            end,
            message: message.to_string(),
        });
    }

    fn refuse(&mut self, start: usize, end: usize, message: &str) {
        self.check.refused.push(Finding {
            start,
            end,
            message: message.to_string(),
        });
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    /// `a|b|c`.
    fn alternation(&mut self, depth: usize) -> Node {
        let start = self.pos;
        let mut branches = vec![self.concatenation(depth)];
        // libyara refuses an alternative that starts empty (`|a`, `(|a)`);
        // later branches may be (`a|`, `a||b`). YARA-X takes it.
        if self.peek() == Some(b'|') && self.pos == start {
            self.yara_x_only(
                self.pos,
                self.pos + 1,
                "An empty first alternative in a regular expression (`(|a)`)",
            );
        }
        while self.peek() == Some(b'|') && self.check.errors.is_empty() {
            self.pos += 1;
            branches.push(self.concatenation(depth));
        }
        if branches.len() == 1 {
            let mut only = branches.pop().unwrap_or_default();
            only.some_branch_dot_only = only.dot_only;
            return only;
        }
        Node {
            nullable: branches.iter().any(|b| b.nullable),
            some_branch_dot_only: branches.iter().any(|b| b.dot_only),
            dot_only: false,
            starts_dot: false,
            all_dots: false,
            atoms: Atoms::Alt(branches.into_iter().map(|b| b.atoms).collect()),
        }
    }

    fn concatenation(&mut self, depth: usize) -> Node {
        let mut runs = Vec::new();
        let mut current = Vec::new();
        let mut items = 0;
        let mut nullable = true;
        // Leading `.` items (`..`, `.{3}`, `(.)`) are an any-byte prefix
        // still; the first other item decides whether an unbounded `.`
        // follows them (`.{3}.*foo`, `.(a|.*)foo`).
        let mut leading = true;
        let mut starts_dot = false;
        let mut all_dots = true;
        let mut dot_only = false;
        let mut lone_group_starts_dot = false;
        while let Some(c) = self.peek() {
            if !self.check.errors.is_empty() || c == b'|' || (c == b')' && depth > 0) {
                break;
            }
            if c == b')' {
                self.error(self.pos, self.pos, "unbalanced )");
                break;
            }
            let start = self.pos;
            let item = self.atom(depth);
            if !self.check.errors.is_empty() {
                break;
            }
            let quantified_from = self.pos;
            let (optional, repeated) = self.quantifier(start, item == Item::Dot);
            let unbounded = repeated && self.unbounded_quantifier(quantified_from);
            let quantified = self.pos > quantified_from;
            // `\b`, `^`, `$` match no byte.
            let empty = matches!(item, Item::Assertion);
            nullable &= optional || empty || matches!(&item, Item::Group(g) if g.nullable);
            let dots = match &item {
                Item::Dot => true,
                Item::Group(g) => g.all_dots,
                _ => false,
            };
            if leading {
                let starts = match &item {
                    Item::Dot => unbounded,
                    Item::Group(g) if !quantified => g.dot_only || g.some_branch_dot_only,
                    _ => false,
                };
                starts_dot |= starts;
                leading = !starts && dots;
            }
            if items == 0 {
                dot_only = match &item {
                    Item::Dot => unbounded,
                    Item::Group(g) if !quantified => g.dot_only,
                    _ => false,
                };
                lone_group_starts_dot =
                    matches!(&item, Item::Group(g) if !quantified && g.starts_dot);
            }
            all_dots &= dots;
            items += 1;
            match item {
                Item::Byte(b) if !optional && !repeated => current.push(b),
                // `a+`: one `a` for sure, then not necessarily what follows.
                Item::Byte(b) if !optional => {
                    current.push(b);
                    runs.push(Atoms::Run(std::mem::take(&mut current)));
                }
                other => {
                    if !current.is_empty() {
                        runs.push(Atoms::Run(std::mem::take(&mut current)));
                    }
                    if let Item::Group(inner) = other
                        && !optional
                    {
                        runs.push(inner.atoms);
                    }
                }
            }
        }
        if !current.is_empty() {
            runs.push(Atoms::Run(current));
        }
        let atoms = match runs.len() {
            0 => Atoms::None,
            1 => runs.pop().unwrap_or_default(),
            _ => Atoms::Seq(runs),
        };
        let dot_only = items == 1 && dot_only;
        Node {
            atoms,
            nullable,
            dot_only,
            some_branch_dot_only: dot_only,
            all_dots: items > 0 && all_dots,
            // `(.*foo)` alone starts with `.*`; `(.*foo)bar` does not.
            starts_dot: starts_dot || (items == 1 && lone_group_starts_dot),
        }
    }

    /// After `(`, at `?`: YARA-X's group heads (the `regex` crate's).
    /// `Some(true)` a group whose body follows (`(?:`, `(?i:`, `(?P<n>`,
    /// `(?<n>`), `Some(false)` flags alone (`(?i)`), `None` none of them
    /// (a look-around, an unknown flag, the end of the text).
    fn group_head(&mut self) -> Option<bool> {
        self.pos += 1;
        let name = if self.src[self.pos..].starts_with(b"P<") {
            self.pos += 2;
            true
        } else if self.peek() == Some(b'<') {
            self.pos += 1;
            true
        } else {
            false
        };
        if name {
            // YARA-X's names (regex-syntax): a letter or `_`, then letters,
            // digits, `_`, `.`, `[`, `]`; each name once.
            let rest = &self.src[self.pos..];
            if !rest
                .first()
                .is_some_and(|&b| b.is_ascii_alphabetic() || b == b'_')
            {
                return None;
            }
            let len = rest
                .iter()
                .take_while(|&&b| {
                    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'[' | b']')
                })
                .count();
            let group = rest[..len].to_vec();
            self.pos += len;
            if self.peek() != Some(b'>') || !self.names.insert(group) {
                return None;
            }
            self.pos += 1;
            return Some(true);
        }
        // Flags: each at most once, one `-` followed by a flag, and at
        // least one flag before `)`.
        let mut negated = false;
        let mut seen: Vec<u8> = Vec::new();
        let mut after_dash = false;
        while let Some(c) = self.peek() {
            self.pos += 1;
            match c {
                b'-' if !negated => {
                    negated = true;
                    after_dash = true;
                }
                b'i' | b'm' | b's' | b'x' | b'U' | b'R' | b'u' if !seen.contains(&c) => {
                    if c == b'u' {
                        self.unicode = !negated;
                    }
                    seen.push(c);
                    after_dash = false;
                }
                b':' if !after_dash => return Some(true),
                b')' if !after_dash && !seen.is_empty() => return Some(false),
                _ => return None,
            }
        }
        None
    }

    /// Whether the quantifier at `from..self.pos` has no upper bound.
    fn unbounded_quantifier(&self, from: usize) -> bool {
        let q = &self.src[from..self.pos];
        q.iter().any(|b| matches!(b, b'*' | b'+')) || q.windows(2).any(|w| w == b",}")
    }

    fn atom(&mut self, depth: usize) -> Item {
        let start = self.pos;
        let Some(c) = self.peek() else {
            return Item::Other;
        };
        self.pos += 1;
        match c {
            b'(' => {
                // Flags set in a group end with it; `(?u)` alone lasts to
                // the end of the group around it.
                let outer = self.unicode;
                if self.peek() == Some(b'?') {
                    match self.group_head() {
                        Some(true) => {}
                        // `(?i)`: flags for the rest, matching nothing.
                        Some(false) => {
                            self.yara_x_only(
                                start,
                                self.pos,
                                "A `(?` group in a regular expression",
                            );
                            return Item::Assertion;
                        }
                        None => {
                            self.error(start, self.pos.max(start + 2), "invalid group: YARA-X takes `(?:`, `(?flags:`, `(?flags)`, `(?P<name>` and `(?<name>`");
                            return Item::Other;
                        }
                    }
                    self.yara_x_only(start, start + 2, "A `(?` group in a regular expression");
                }
                if depth >= MAX_GROUP_DEPTH {
                    self.error(
                        start,
                        start,
                        "regular expression nested too deeply: YARA-X takes at most 250 levels of groups, repetitions and alternatives",
                    );
                    return Item::Other;
                }
                let inner = self.alternation(depth + 1);
                if self.check.errors.is_empty() {
                    if self.peek() == Some(b')') {
                        self.pos += 1;
                    } else {
                        self.error(start, start, "missing )");
                    }
                }
                self.unicode = outer;
                Item::Group(inner)
            }
            b'[' => {
                self.class(start);
                Item::Other
            }
            b'.' => Item::Dot,
            b'^' | b'$' => Item::Assertion,
            b'*' | b'+' | b'?' => {
                self.error(start, start, "nothing to repeat");
                Item::Other
            }
            b'{' => {
                if self.repeat_bounds().is_some() {
                    self.error(start, self.pos, "nothing to repeat");
                } else if !self.yara_x_brace(start) {
                    self.refuse(
                        start,
                        start + 1,
                        "YARA-X requires `{` to be escaped outside a repetition (`\\{`)",
                    );
                }
                Item::Byte(b'{')
            }
            b'\\' => self.escape(start, false),
            other => Item::Byte(other),
        }
    }

    /// After `\`. In a class, `\b` is a backspace in neither engine's
    /// sense; libyara refuses it there like any other non-literal.
    fn escape(&mut self, start: usize, in_class: bool) -> Item {
        let Some(c) = self.peek() else {
            self.error(start, start, "illegal escape sequence");
            return Item::Other;
        };
        self.pos += 1;
        match c {
            b'w' | b'W' | b's' | b'S' | b'd' | b'D' => Item::Other,
            b'b' | b'B' if !in_class => {
                if self.unicode {
                    self.refuse(
                        start,
                        self.pos,
                        "YARA-X refuses a word boundary (`\\b`, `\\B`) after `(?u)`",
                    );
                }
                Item::Assertion
            }
            b'0'..=b'9' if !in_class => {
                self.error(start, self.pos, "backreferences are not allowed");
                Item::Other
            }
            b'x' => {
                // Two hex digits, and nothing else (#2592, proved).
                match hex_escape(self.src, self.pos) {
                    Some(v) => {
                        self.pos += 2;
                        Item::Byte(v)
                    }
                    None => {
                        self.error(start, self.pos, "illegal escape sequence");
                        Item::Other
                    }
                }
            }
            b'n' => Item::Byte(b'\n'),
            b't' => Item::Byte(b'\t'),
            b'r' => Item::Byte(b'\r'),
            b'f' => Item::Byte(0x0c),
            b'a' => Item::Byte(0x07),
            // YARA-X reads these as anchors or a vertical tab; libyara as
            // the letter. Neither refuses them.
            b'A' | b'z' | b'v' if !in_class => Item::Byte(c),
            c if c.is_ascii_alphanumeric() => {
                // libyara warns "unknown escape sequence" and reads the
                // character; YARA-X refuses it.
                self.refuse(
                    start,
                    self.pos,
                    &format!(
                        "unknown escape sequence `\\{}`: YARA-X refuses it",
                        c as char
                    ),
                );
                Item::Byte(c)
            }
            c => Item::Byte(c),
        }
    }

    fn class(&mut self, start: usize) {
        if self.peek() == Some(b'^') {
            self.pos += 1;
        }
        // A `]` first is a literal.
        if self.peek() == Some(b']') {
            self.pos += 1;
        }
        loop {
            let Some(c) = self.peek() else {
                self.error(start, self.pos, "missing terminating ] for character class");
                return;
            };
            if c == b']' {
                self.pos += 1;
                return;
            }
            let item_start = self.pos;
            let low = self.class_char();
            if !self.check.errors.is_empty() {
                return;
            }
            if self.peek() == Some(b'-') && self.src.get(self.pos + 1).is_some_and(|&n| n != b']') {
                self.pos += 1;
                let high = self.class_char();
                if let (Some(lo), Some(hi)) = (low, high)
                    && hi < lo
                {
                    self.error(item_start, self.pos, "bad character range");
                    return;
                }
            }
        }
    }

    /// One class member: its byte, or `None` for a class escape (`\w`).
    fn class_char(&mut self) -> Option<u8> {
        let start = self.pos;
        let c = self.peek()?;
        self.pos += 1;
        if c != b'\\' {
            return Some(c);
        }
        match self.escape(start, true) {
            Item::Byte(b) => Some(b),
            _ => None,
        }
    }

    /// Whether YARA-X reads the `{` at `start` that libyara takes as a
    /// literal: a repetition with blanks (`{1, 2}`), or `\b{start}`,
    /// `\b{end}`, `\b{start-half}`, `\b{end-half}`.
    fn yara_x_brace(&self, start: usize) -> bool {
        let Some(close) = self.brace_end(start + 1) else {
            return false;
        };
        // Body bytes are ASCII.
        let Ok(body) = std::str::from_utf8(&self.src[start + 1..close]) else {
            return false;
        };
        if start >= 2
            && &self.src[start - 2..start] == b"\\b"
            && matches!(body, "start" | "end" | "start-half" | "end-half")
        {
            return true;
        }
        let number = |s: &str| {
            let s = s.trim_matches(' ');
            !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
        };
        match body.split_once(',') {
            None => number(body),
            Some((a, b)) => {
                let (a_empty, b_empty) = (
                    a.trim_matches(' ').is_empty(),
                    b.trim_matches(' ').is_empty(),
                );
                (number(a) || a_empty) && (number(b) || b_empty) && !(a_empty && b_empty)
            }
        }
    }

    /// The `}` that closes a brace body starting at `from` (`brace_close`),
    /// its reads counted in the tests.
    fn brace_end(&self, from: usize) -> Option<usize> {
        #[cfg(test)]
        if BRACE_AS_BEFORE.get() {
            return self.src[from..]
                .iter()
                .position(|&b| b == b'}')
                .map(|c| from + c);
        }
        let (found, read) = brace_close(self.src, from);
        #[cfg(test)]
        BRACE_READS.set(BRACE_READS.get() + read);
        #[cfg(not(test))]
        let _ = read;
        found
    }

    /// `{n}`, `{n,}`, `{,m}`, `{n,m}` at `self.pos` (just after `{`).
    /// Advances past `}` and returns the bounds when it is one.
    fn repeat_bounds(&mut self) -> Option<(u32, Option<u32>)> {
        let close = self.brace_end(self.pos)? - self.pos;
        // Body bytes are ASCII.
        let body = std::str::from_utf8(&self.src[self.pos..self.pos + close]).ok()?;
        let (lo, hi) = match body.split_once(',') {
            None => {
                let n = parse_bound(body)?;
                (n, Some(n))
            }
            Some((a, b)) => {
                let lo = if a.is_empty() { 0 } else { parse_bound(a)? };
                let hi = if b.is_empty() {
                    None
                } else {
                    Some(parse_bound(b)?)
                };
                if a.is_empty() && b.is_empty() {
                    return None;
                }
                (lo, hi)
            }
        };
        self.pos += close + 1;
        Some((lo, hi))
    }

    /// The quantifiers after an atom. Returns whether they make the atom
    /// optional (`?`, `*`, `{0,..}`), and whether there is one at all.
    /// YARA-X repeats a repetition (`a++`, `a*+`, `a{2}*`) where libyara
    /// has a syntax error.
    fn quantifier(&mut self, atom_start: usize, dot: bool) -> (bool, bool) {
        let mut found = (false, false);
        loop {
            let from = self.pos;
            let (optional, any) = self.single_quantifier(atom_start, dot);
            if !any {
                return found;
            }
            if found.1 {
                self.yara_x_only(from, self.pos, "A repetition of a repetition");
            }
            found = (found.0 || optional, true);
        }
    }

    /// One quantifier and its lazy `?`.
    fn single_quantifier(&mut self, atom_start: usize, dot: bool) -> (bool, bool) {
        let start = self.pos;
        let mut unbounded = false;
        let optional = match self.peek() {
            Some(b'*') => {
                self.pos += 1;
                unbounded = true;
                true
            }
            Some(b'?') => {
                self.pos += 1;
                true
            }
            Some(b'+') => {
                self.pos += 1;
                unbounded = true;
                false
            }
            Some(b'{') => {
                self.pos += 1;
                match self.repeat_bounds() {
                    Some((lo, hi)) => {
                        if lo > RE_MAX_RANGE || hi.is_some_and(|h| h > RE_MAX_RANGE) {
                            self.error(start, self.pos, "repeat interval too large");
                        } else if hi.is_some_and(|h| h < lo) {
                            self.error(start, self.pos, "bad repeat interval");
                        }
                        unbounded = hi.is_none();
                        lo == 0
                    }
                    None => {
                        // A literal `{` after the atom: the next atom.
                        self.pos = start;
                        return (false, false);
                    }
                }
            }
            _ => return (false, false),
        };
        let _ = atom_start;
        if dot && unbounded {
            self.check.unbounded_dot = true;
        }
        // A lazy quantifier.
        if self.peek() == Some(b'?') {
            self.pos += 1;
            self.check.lazy = true;
        } else {
            self.check.greedy = true;
        }
        (optional, true)
    }
}

fn parse_bound(s: &str) -> Option<u32> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    // Saturate: "repeat interval too large" either way.
    Some(
        s.parse::<u64>()
            .map_or(u32::MAX, |v| u32::try_from(v).unwrap_or(u32::MAX)),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn errors(src: &str) -> Vec<String> {
        check(src).errors.into_iter().map(|f| f.message).collect()
    }

    fn yara_x(src: &str) -> Vec<String> {
        check(src).refused.into_iter().map(|f| f.message).collect()
    }

    fn yara_x_only(src: &str) -> Vec<String> {
        check(src)
            .yara_x_only
            .into_iter()
            .map(|f| f.message)
            .collect()
    }

    /// `brace_close` is the old reading wherever a reading could take the
    /// body: over every text of up to six bytes of an alphabet of braces,
    /// body bytes and others, it finds the first `}` exactly when only body
    /// bytes come before it, and otherwise the body holds a byte that no
    /// repetition and no `\b{…}` word holds (#2948).
    #[test]
    fn brace_close_is_the_first_close_of_a_body() {
        const ALPHABET: &[u8] = b"{}1, sx\t";
        let mut texts: Vec<Vec<u8>> = vec![Vec::new()];
        for _ in 0..6 {
            let mut next = Vec::new();
            for t in &texts {
                for &c in ALPHABET {
                    let mut s = t.clone();
                    s.push(c);
                    let old = s.iter().position(|&b| b == b'}');
                    let body_only =
                        old.is_some_and(|c| s[..c].iter().all(|&b| body_byte_at_run_time(b)));
                    assert_eq!(brace_close(&s, 0).0, old.filter(|_| body_only), "{s:?}");
                    next.push(s);
                }
            }
            texts = next;
        }
    }

    fn body_byte_at_run_time(c: u8) -> bool {
        c.is_ascii_digit() || b", -adefhlnrst".contains(&c)
    }

    /// `check` answers as it did before #2948, when each `{` scan read to the
    /// first `}` after it: everything it reports, over every expression of up
    /// to six bytes of an alphabet of braces, repetition bytes, a blank, a
    /// letter and `\b`, and over the `\b{…}` words (review of #3219).
    #[test]
    fn brace_scans_answer_as_before() {
        let both = |s: &str| {
            BRACE_AS_BEFORE.set(true);
            let before = format!("{:?}", check(s));
            BRACE_AS_BEFORE.set(false);
            (before, format!("{:?}", check(s)))
        };
        const ALPHABET: &[&str] = &["{", "}", "1", ",", " ", "a", "\\b", "x"];
        let mut texts = vec![String::new()];
        for _ in 0..5 {
            let mut next = Vec::new();
            for t in &texts {
                for piece in ALPHABET {
                    let s = format!("{t}{piece}");
                    let (before, now) = both(&s);
                    assert_eq!(before, now, "{s:?}");
                    next.push(s);
                }
            }
            texts = next;
        }
        for word in [
            "start",
            "end",
            "start-half",
            "end-half",
            "stat",
            "1,a",
            "1, 2",
        ] {
            for s in [
                format!("\\b{{{word}}}"),
                format!("a{{{word}}}"),
                format!("\\b{{{word}"),
            ] {
                let (before, now) = both(&s);
                assert_eq!(before, now, "{s:?}");
            }
        }
    }

    /// The `{` scans read a bounded number of bytes per byte of the
    /// expression (#2948): a `{` that starts no repetition is scanned for its
    /// `}` from the repetition's, YARA-X's and the quantifier's reading, and
    /// each used to read to the next `}`, or the end, from every `{`.
    #[test]
    fn brace_scans_are_linear() {
        let n = 20_000;
        let sources = [
            "{".repeat(n),
            format!("{}}}", "{".repeat(n)),
            format!("{}}}", "a{".repeat(n)),
            format!("{}}}", "{1,".repeat(n)),
            "a{1 ".repeat(n),
        ];
        for src in sources {
            BRACE_READS.set(0);
            let _ = check(&src);
            let reads = BRACE_READS.get();
            assert!(
                reads <= 4 * src.len() + 16,
                "{:?}: {reads} reads, {} bytes",
                src.get(..8),
                src.len()
            );
        }
    }

    #[test]
    fn valid_expressions() {
        for re in [
            "abc",
            "a(b|c)+d",
            "[a-z0-9_]{2,8}",
            "\\x41\\.\\/",
            "^foo$",
            "a{,3}",
            "a{2,}?",
            "[]a]",
            "[^\\]]",
            "\\w+\\s\\d\\b",
            "(a|)",
        ] {
            assert!(errors(re).is_empty(), "{re}: {:?}", errors(re));
            assert!(yara_x(re).is_empty(), "{re}: {:?}", yara_x(re));
        }
    }

    #[test]
    fn libyara_errors() {
        assert_eq!(errors("a(b"), ["missing )"]);
        assert_eq!(errors("ab)"), ["unbalanced )"]);
        assert_eq!(errors("[a-"), ["missing terminating ] for character class"]);
        assert_eq!(errors("[z-a]"), ["bad character range"]);
        assert_eq!(errors("a{3,1}"), ["bad repeat interval"]);
        assert_eq!(errors("a{40000}"), ["repeat interval too large"]);
        assert_eq!(errors("*a"), ["nothing to repeat"]);
        assert_eq!(errors("(a)\\1"), ["backreferences are not allowed"]);
        assert_eq!(errors("\\xZZ"), ["illegal escape sequence"]);
        // `from_str_radix` takes a sign: `\x+F` read as 15 (#2592).
        for re in ["\\x+F", "[\\x+F]", "\\x-1", "\\x+"] {
            assert_eq!(errors(re), ["illegal escape sequence"], "{re}");
        }
        assert!(errors("\\xfF[\\x00-\\x7f]").is_empty());
        assert!(errors("タイトル").is_empty());
        assert!(errors("a||b").is_empty());
        assert!(errors("(abc|)").is_empty());
    }

    /// What YARA-X 1.23 takes and libyara refuses, checked against the
    /// wheel: the portability check's, never an error.
    #[test]
    fn yara_x_only_forms() {
        for re in [
            "(|abc)ef",
            "|abc",
            "(?i)abc",
            "ab(?i)c",
            "(?:abc)",
            "(?is:abc)",
            "(?-i:abc)",
            "(?x)a b",
            "(?P<n>abc)",
            "(?<n>abc)",
            "(?i:)abc",
            "ab++c",
            "ab*+c",
            "ab+*c",
            "ab?*c",
            "ab{2}*c",
            "ab+{2}c",
            ".doc+++m",
        ] {
            assert!(errors(re).is_empty(), "{re}: {:?}", errors(re));
            assert!(!yara_x_only(re).is_empty(), "{re}");
        }
        // One finding per repetition of a repetition: `+++` stacks two.
        assert_eq!(yara_x_only("a+++b").len(), 2);
        assert_eq!(yara_x_only("a++b").len(), 1);
        // A lazy `?` after a stack is not one more (`a++?` mixes instead).
        let c = check("ab++?c");
        assert!(c.greedy && c.lazy);
        // YARA-X refuses a word boundary in Unicode mode (E014).
        for re in ["(?u)foo\\b", "(?u)^abc\\Bxyz$", "(?iu)a\\b{start}x"] {
            assert_eq!(yara_x(re).len(), 1, "{re}");
        }
        for re in [
            "(?-u)foo\\b",
            "(?u)^abc(?-u)\\b x",
            "^((?u)abc)\\b x",
            "^(?u:abc)\\b x",
        ] {
            assert!(yara_x(re).is_empty(), "{re}");
        }
        for re in ["(?=abc)", "(?", "(?i", "(?P<>a)", "(?<n"] {
            assert!(
                errors(re)[0].contains("invalid group"),
                "{re}: {:?}",
                errors(re)
            );
        }
        assert!(yara_x_only("a||b").is_empty());
    }

    #[test]
    fn yara_x_refusals() {
        assert_eq!(yara_x("\\Release").len(), 1);
        assert_eq!(yara_x("abc{").len(), 1);
        assert!(errors("abc{").is_empty());
        // What YARA-X 1.23 refuses and accepts, checked against the wheel.
        for re in ["\\c", "a{x}", "a{}", "a{,}", "\\b{foo}", "\\B{start}"] {
            assert_eq!(yara_x(re).len(), 1, "{re}");
        }
        for re in [
            "\\Aabc",
            "abc\\z",
            "a\\vb",
            "a{1, 2}",
            "a{ 1}",
            "\\b{start}abc",
            "abc\\b{end-half}",
        ] {
            assert!(yara_x(re).is_empty(), "{re}: {:?}", yara_x(re));
        }
    }

    /// Group heads as YARA-X 1.23.0 reads them, checked against the wheel.
    #[test]
    fn group_heads_follow_yara_x() {
        for re in [
            "(?P<n>a)(?P<n>b)",
            "(?P<n>a)(?<n>b)",
            "(?<1a>a)",
            "(?i-)a",
            "(?-)a",
            "(?)a",
            "(?ii)a",
            "(?i-i)a",
            "(?i--s)a",
            "(?i-:a)",
        ] {
            assert_eq!(errors(re).len(), 1, "{re}");
        }
        for re in [
            "(?<_a>a)",
            "(?<a.b>a)",
            "(?<a[1]>a)",
            "(?:)a",
            "(?-i:a)",
            "(?P<a>x)(?P<b>y)",
            "(?i)a",
            "(?is-mx:a)",
        ] {
            assert!(errors(re).is_empty(), "{re}: {:?}", errors(re));
        }
    }

    /// YARA-X refuses a regexp nested past its limit (E014); 250 bare
    /// groups around one byte compile, 251 do not (checked against the
    /// 1.23.0 wheel). Far deeper text stops at the limit instead of
    /// overflowing the stack, plain or `(?:` groups.
    #[test]
    fn nesting_stops_at_yara_xs_limit() {
        let nest = |open: &str, n: usize| format!("{}a{}", open.repeat(n), ")".repeat(n));
        assert!(errors(&nest("(", 250)).is_empty());
        assert_eq!(errors(&nest("(", 251)).len(), 1);
        let deep = nest("(?:a|", 100_000);
        let run = std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(move || errors(&deep).len())
            .expect("a thread");
        assert_eq!(run.join().expect("no overflow"), 1);
    }

    /// YARA-X 1.23's verdicts (E014, E045), checked against the wheel.
    #[test]
    fn empty_matches_and_arbitrary_prefixes() {
        for (re, empty) in [
            ("a?", true),
            ("a*b*", true),
            ("(a|b)?", true),
            ("(foo|)", true),
            ("(a||b)", true),
            ("a|", true),
            ("\\b", true),
            ("a{0,3}", true),
            ("a(foo|)b", false),
            ("(foo|)b", false),
            ("\\bfoo", false),
            ("(a|)?b", false),
        ] {
            assert_eq!(check(re).can_match_empty, empty, "{re}");
        }
        for (re, lead) in [
            (".*foo", true),
            (".+foo", true),
            (".{2,}foo", true),
            (".*?foo", true),
            ("(.*)foo", true),
            ("((.*))foo", true),
            ("(.*|x)foo", true),
            ("(x|.*)foo", true),
            ("(.*foo)", true),
            ("..{10,}foo", true),
            (".{3}.*foo", true),
            (".?.*foo", true),
            ("(.).*foo", true),
            (".(a|.*)foo", true),
            (".{2}(.*foo)", false),
            (".*(a)", true),
            ("a.*foo", false),
            (".{0,5}foo", false),
            ("(.*foo|bar)", false),
            ("(.*foo)bar", false),
            (".*foo|bar", false),
            ("[^a]*foo", false),
        ] {
            assert_eq!(check(re).leading_unbounded_dot, lead, "{re}");
        }
    }

    #[test]
    fn atoms_follow_libyara() {
        let len = |b: &[u8]| i32::try_from(b.len()).ok();
        assert_eq!(check("abc?d").atoms.best(&len), Some(2));
        assert_eq!(check("a.bcd").atoms.best(&len), Some(3));
        // The weakest branch decides.
        assert_eq!(check("abcd|ef").atoms.best(&len), Some(2));
        assert_eq!(check("(abcd|e.)x").atoms.best(&len), Some(1));
        assert_eq!(check("(\\xC6\\x45.{2}){25}").atoms.best(&len), Some(2));
        assert_eq!(check("(ab)?c").atoms.best(&len), Some(1));
        assert_eq!(check("a+b+c").atoms.best(&len), Some(1));
        assert_eq!(check("xab+c").atoms.best(&len), Some(3));
        let c = check("a.*b.*?c");
        assert!(c.greedy && c.lazy && c.unbounded_dot);
        assert!(!check("a.{0,5}b").unbounded_dot);
        assert_eq!(check(".*").atoms.best(&len), None);
    }
}
