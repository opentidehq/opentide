//! The body of a `/regexp/` term, checked the way Elasticsearch builds it.
//!
//! `query_string` hands the text between the slashes to Lucene's `RegExp`
//! with every optional syntax flag on (`RegExp.ALL`, plus the complement
//! operator `~`), then determinizes the automaton with a work limit of
//! 10 000 (`max_determinized_states`). Lucene's regular expressions are their
//! own grammar, not PCRE: `\b`, `\n`, and `(?i)` mean something else or
//! nothing at all.
//!
//! The parser and the automaton constructions follow Lucene 10.5.2 and
//! 9.12.0 (`org.apache.lucene.util.automaton.RegExp` and `Operations`,
//! Apache-2.0, which derive from dk.brics.automaton), so the determinization
//! effort (the sum of NFA-state-set sizes over the subset construction) is
//! the one Lucene counts. Elasticsearch 9.x runs Lucene 10 and 8.19 runs
//! Lucene 9; they differ in how they build automata and in one corner of
//! character-class syntax. `crates/opentide-lucene/tests/regexp_oracle.rs`
//! compares this module with the Lucene jars.
//!
//! dk.brics.automaton notice, retained as its licence requires:
//!
//! Copyright (c) 2001-2009 Anders Moeller
//! All rights reserved.
//!
//! Redistribution and use in source and binary forms, with or without
//! modification, are permitted provided that the following conditions
//! are met:
//! 1. Redistributions of source code must retain the above copyright
//!    notice, this list of conditions and the following disclaimer.
//! 2. Redistributions in binary form must reproduce the above copyright
//!    notice, this list of conditions and the following disclaimer in the
//!    documentation and/or other materials provided with the distribution.
//! 3. The name of the author may not be used to endorse or promote products
//!    derived from this software without specific prior written permission.
//!
//! THIS SOFTWARE IS PROVIDED BY THE AUTHOR ``AS IS'' AND ANY EXPRESS OR
//! IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES
//! OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
//! IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY DIRECT, INDIRECT,
//! INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT
//! NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
//! DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
//! THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
//! (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF
//! THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

#![expect(
    clippy::many_single_char_names,
    reason = "the automata name states, transitions and automata as Lucene does (`s`, `d`, `a`, `n`)"
)]

use vstd::prelude::*;

/// What Elasticsearch does with one regexp body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Ok,
    /// `RegExp` rejects the text. `at` is a char index into the body.
    Invalid {
        at: usize,
        message: String,
    },
    /// Determinization needs more effort than the limit allows.
    TooComplex,
    /// Lucene 9 only: a finite automaton deeper than its 1000-level
    /// recursion limit (`input automaton is too large`).
    TooLarge,
    /// Nested deeper than [`MAX_DEPTH`] levels: past what this checker
    /// reads (Lucene's own parser has no limit of its own but the stack).
    TooDeep,
    /// Building or determinizing it needs more work than this checker spends
    /// on one regexp (`WORK_BUDGET`): no verdict on its complexity. Lucene
    /// itself refuses most such regexps as too complex, or takes seconds on
    /// them, but not all: an intersection with a short literal can be cheap
    /// for Lucene and still exceed the budget here (#2899).
    Unchecked,
}

/// The deepest expression the checker reads, in levels of operators: each
/// group, `~`, repetition and `&`, and each `|` or concatenation chain
/// (however long), is one level over what it holds. Past it, one warning and
/// no other finding. The checker runs in loops at any depth; the bound keeps
/// its work on pathological bodies predictable, and it is the bound
/// Elasticsearch puts on EQL (`eql_expression_depth`) and the YARA checker
/// puts on groups. A detection's regexp nests a handful of levels.
pub const MAX_DEPTH: usize = 250;

/// The Lucene line an Elasticsearch stack builds regexps with. Syntax is the
/// same; the automaton constructions, and so the determinization effort,
/// differ.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stack {
    /// Elasticsearch 8.19: Lucene 9.12 minimizes after most steps.
    Es8,
    /// Elasticsearch 9.x: Lucene 10 builds one NFA and determinizes it once.
    Es9,
}

pub fn check(body: &str, stack: Stack) -> Verdict {
    check_counted(body, stack).0
}

/// [`check`], and the work its automata constructions did (the units
/// `WORK_BUDGET` bounds): what a test holds to a bound, which a clock cannot.
/// Not part of the API.
#[doc(hidden)]
pub fn check_counted(body: &str, stack: Stack) -> (Verdict, u64) {
    let mut work = 0u64;
    let verdict = check_with(body, stack, &mut work);
    (verdict, work)
}

fn check_with(body: &str, stack: Stack, total: &mut u64) -> Verdict {
    let chars: Vec<char> = body.chars().collect();
    let parsed = match Parser::new(&chars, stack).parse() {
        Ok(re) => re,
        Err(e) if e.too_deep => return Verdict::TooDeep,
        Err(e) => {
            return Verdict::Invalid {
                at: e.at,
                message: e.message,
            };
        }
    };
    if parsed.depth() > MAX_DEPTH {
        return Verdict::TooDeep;
    }
    if let Some(name) = parsed.first_automaton_name() {
        return Verdict::Invalid {
            at: 0,
            message: format!("`<{name}>` names an automaton, and Elasticsearch defines none"),
        };
    }
    let complex = match stack {
        Stack::Es8 => too_complex(&parsed, stack, total),
        Stack::Es9 => {
            // Recent 9.x releases collapse runs of quantifiers (`+?` becomes
            // `*`) before parsing; earlier ones do not. Report complexity
            // only when both readings agree. The collapsed reading is the
            // cheap one (a run of `+` after a character builds one automaton
            // instead of one nested as deep as the run, which doubles at each
            // level: #2896), so it goes first, and the other is built only
            // when the collapsed one is too complex too.
            let collapsed = collapse_quantifiers(body);
            if collapsed == body {
                too_complex(&parsed, stack, total)
            } else {
                let chars: Vec<char> = collapsed.chars().collect();
                let reread = match Parser::new(&chars, stack).parse() {
                    Ok(re) => too_complex(&re, stack, total),
                    Err(_) => None,
                };
                if reread == Some(Verdict::TooComplex) {
                    too_complex(&parsed, stack, total)
                } else {
                    reread
                }
            }
        }
    };
    complex.unwrap_or(Verdict::Ok)
}

/// The one text a regexp matches, on Elasticsearch 9. `None` where it matches
/// several or none, is no regexp or is too large to tell.
#[must_use]
pub fn the_one_text(body: &str) -> Option<String> {
    let one = automaton(body)?;
    let mut text = String::new();
    let mut state = 0;
    // Longer than there are states, it would go in a circle.
    for _ in 0..=one.len() {
        let steps = one.trans.get(state)?;
        match (*one.accept.get(state)?, steps.as_slice()) {
            (true, []) => return Some(text),
            (false, [(low, high, to)]) if low == high => {
                text.push(char::from_u32(*low)?);
                state = *to;
            }
            _ => return None,
        }
    }
    None
}

/// What a regexp is as a deterministic automaton.
fn automaton(body: &str) -> Option<Automaton> {
    let chars: Vec<char> = body.chars().collect();
    let parsed = Parser::new(&chars, Stack::Es9).parse().ok()?;
    if parsed.depth() > MAX_DEPTH || parsed.first_automaton_name().is_some() {
        return None;
    }
    let mut work = 0u64;
    let built = parsed.build(Stack::Es9, &mut work).ok()?;
    determinize(built, DETERMINIZE_WORK_LIMIT, &mut work).ok()
}

/// Whether a regexp matches every text, on Elasticsearch 9. `None` where it is
/// no regexp or too large to tell.
#[must_use]
pub fn matches_everything(body: &str) -> Option<bool> {
    let one = automaton(body)?;
    if one.len() == 0 {
        // `#`: it matches nothing.
        return Some(false);
    }
    // A deterministic automaton takes every text when each state it can be in
    // accepts and goes on with every character.
    let mut seen = vec![false; one.len()];
    let mut next = vec![0];
    while let Some(state) = next.pop() {
        if std::mem::replace(seen.get_mut(state)?, true) {
            continue;
        }
        if !*one.accept.get(state)? {
            return Some(false);
        }
        let mut steps = one.trans.get(state)?.clone();
        steps.sort_unstable();
        let mut from = MIN_CODE_POINT;
        for (low, high, to) in steps {
            if low > from {
                return Some(false);
            }
            from = from.max(high.saturating_add(1));
            next.push(to);
        }
        if from <= MAX_CODE_POINT {
            return Some(false);
        }
    }
    Some(true)
}

/// One thing Elasticsearch would object to in a regexp body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Problem {
    /// `Error` when both 8.19 (Lucene 9.12) and 9.x (Lucene 10) reject it,
    /// `Warning` when one does or when it depends on an index setting.
    pub severity: opentide_core::Severity,
    /// Character index into the body, when the problem has one position.
    pub at: Option<usize>,
    pub message: String,
    /// A syntax error (as opposed to complexity or length).
    pub syntax: bool,
}

/// What Elasticsearch makes of a Lucene `RegExp` body compiled with
/// `ALL | DEPRECATED_COMPLEMENT`: the `query_string` `/…/` term, EQL `regex`,
/// and ES|QL `RLIKE` all compile it this way.
pub fn elasticsearch_problems(body: &str) -> Vec<Problem> {
    // The problems are a function of the body, and finding them can cost tens of
    // milliseconds (two automata constructions that run up to `WORK_BUDGET`): an
    // editor analyses the same buffer again at every keystroke and every request
    // (#3011), so the last bodies' answers are kept.
    if body.len() > MEMO_BODY_LIMIT {
        return find_problems(body);
    }
    let memo = memo();
    let kept = memo
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .get(body)
        .cloned();
    if let Some(problems) = kept {
        return problems;
    }
    let problems = find_problems(body);
    let mut memo = memo
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if memo.len() >= MEMO_ENTRIES {
        memo.clear();
    }
    memo.insert(body.to_owned(), problems.clone());
    problems
}

/// The bodies [`elasticsearch_problems`] remembers: at most this many, and none longer
/// than [`MEMO_BODY_LIMIT`] bytes, so the memory held is bounded (about a megabyte).
const MEMO_ENTRIES: usize = 256;

/// The longest body [`elasticsearch_problems`] remembers, in bytes.
const MEMO_BODY_LIMIT: usize = 4096;

fn memo() -> &'static std::sync::Mutex<std::collections::HashMap<String, Vec<Problem>>> {
    static MEMO: std::sync::OnceLock<
        std::sync::Mutex<std::collections::HashMap<String, Vec<Problem>>>,
    > = std::sync::OnceLock::new();
    MEMO.get_or_init(Default::default)
}

thread_local! {
    static COMPUTED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static WORKED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// How many times this thread has found a body's problems rather than remembered them
/// ([`elasticsearch_problems`]): what a test holds to a bound, which a clock cannot.
/// Not part of the API.
#[doc(hidden)]
pub fn problems_computed_here() -> u64 {
    COMPUTED.with(std::cell::Cell::get)
}

/// The work units ([`check_counted`]) this thread's [`elasticsearch_problems`] spent on the
/// bodies it found the problems of: what a test holds to a bound, which a clock cannot.
/// Not part of the API.
#[doc(hidden)]
pub fn problems_work_here() -> u64 {
    WORKED.with(std::cell::Cell::get)
}

fn find_problems(body: &str) -> Vec<Problem> {
    use opentide_core::Severity;
    COMPUTED.with(|n| n.set(n.get() + 1));
    let (es9, work9) = check_counted(body, Stack::Es9);
    let (es8, work8) = check_counted(body, Stack::Es8);
    WORKED.with(|n| n.set(n.get().saturating_add(work9).saturating_add(work8)));
    let deep = |stack: &str| {
        format!(
            "{stack} reads it this far, but it nests more than {MAX_DEPTH} levels, which opentide does not check"
        )
    };
    // Lucene 9 and 10 read `[\x-y]` differently; everything else parses alike.
    // So one stack can stop on a syntax error before the depth the other
    // reaches: that error is still a finding.
    let invalid = match (&es8, &es9) {
        (Verdict::Invalid { at, message }, Verdict::TooDeep) => Some((
            Severity::Warning,
            *at,
            format!("{message} (Elasticsearch 8.19 rejects it; {})", deep("9.x")),
        )),
        (Verdict::TooDeep, Verdict::Invalid { at, message }) => Some((
            Severity::Warning,
            *at,
            format!("{message} (Elasticsearch 9.x rejects it; {})", deep("8.19")),
        )),
        (Verdict::TooDeep, _) | (_, Verdict::TooDeep) => {
            return vec![Problem {
                severity: Severity::Warning,
                at: None,
                message: format!(
                    "this regular expression nests more than {MAX_DEPTH} levels (each group, `~`, repetition, `&`, and `|` or concatenation counts one); opentide does not check it"
                ),
                syntax: false,
            }];
        }
        (Verdict::Invalid { at, message }, Verdict::Invalid { .. }) => {
            Some((Severity::Error, *at, message.clone()))
        }
        (Verdict::Invalid { at, message }, _) => Some((
            Severity::Warning,
            *at,
            format!("{message} (Elasticsearch 8.19 rejects it, 9.x accepts it)"),
        )),
        (_, Verdict::Invalid { at, message }) => Some((
            Severity::Warning,
            *at,
            format!("{message} (Elasticsearch 9.x rejects it, 8.19 accepts it)"),
        )),
        _ => None,
    };
    if let Some((severity, at, message)) = invalid {
        return vec![Problem {
            severity,
            at: Some(at),
            message: format!("invalid Lucene regular expression: {message}"),
            syntax: true,
        }];
    }
    let mut out: Vec<Problem> = complexity_problem(&es8, &es9).into_iter().collect();
    // Elasticsearch's default `index.max_regex_length`.
    if body.encode_utf16().count() > 1000 {
        out.push(Problem {
            severity: Severity::Warning,
            at: None,
            message: "this regular expression is longer than Elasticsearch's default `index.max_regex_length` (1000), so the query fails unless the index raises it".into(),
            syntax: false,
        });
    }
    out
}

/// The finding for the complexity verdicts of the two stacks, if any.
fn complexity_problem(es8: &Verdict, es9: &Verdict) -> Option<Problem> {
    use opentide_core::Severity;
    let rejected9 = *es9 == Verdict::TooComplex;
    let rejected8 = matches!(es8, Verdict::TooComplex | Verdict::TooLarge);
    let cause = if *es8 == Verdict::TooLarge && !rejected9 {
        "its matches can be longer than Lucene 9's 1000-state recursion limit"
    } else {
        "determinizing it needs more work than `max_determinized_states` (10000) allows; narrow bounded repeats such as `.{1,128}`"
    };
    // 9.x's check ran out of `WORK_BUDGET` (#2899). Lucene 10 refuses most such
    // regexps, or takes seconds on them, so this is a finding rather than
    // nothing; but not all, so it says the regexp was not checked rather than
    // that it is refused. An 8.19 check that runs out stays silent: Lucene 9's
    // minimizing runs out on long bodies it accepts, such as `.{10000,}`.
    let unchecked9 = *es9 == Verdict::Unchecked;
    let too_large_to_check = "too large for opentide to check against 9.x's `max_determinized_states` (10000); nested repetitions such as `((a+)+)+` and intersections (`&`) double the work at each level";
    match (rejected8, rejected9) {
        (true, false) if unchecked9 => Some(Problem {
            severity: Severity::Warning,
            at: None,
            message: format!(
                "Elasticsearch 8.19 cannot compile this regular expression ({cause}); it is {too_large_to_check}"
            ),
            syntax: false,
        }),
        (false, false) if unchecked9 => Some(Problem {
            severity: Severity::Warning,
            at: None,
            message: format!(
                "Elasticsearch 9.x may refuse this regular expression as too complex: it is {too_large_to_check}"
            ),
            syntax: false,
        }),
        (true, true) => Some(Problem {
            severity: Severity::Error,
            at: None,
            message: format!("Elasticsearch cannot compile this regular expression: {cause}"),
            syntax: false,
        }),
        (true, false) | (false, true) => Some(Problem {
            severity: Severity::Warning,
            at: None,
            message: format!(
                "Elasticsearch {} cannot compile this regular expression ({cause}); {}",
                if rejected9 { "9.x" } else { "8.19" },
                match (rejected9, es8) {
                    // 8.19's check ran out of `WORK_BUDGET`: not an acceptance.
                    (true, Verdict::Unchecked) => "8.19 is too large for opentide to check",
                    (true, _) => "8.19 accepts it",
                    (false, _) => "9.x accepts it",
                },
            ),
            syntax: false,
        }),
        (false, false) => None,
    }
}

/// The compile verdict: `Unchecked` when the construction ran out of
/// `WORK_BUDGET`, `None` when it is too large to build (`MAX_STATES`).
fn too_complex(re: &Re, stack: Stack, total: &mut u64) -> Option<Verdict> {
    // The work this check has done, against `WORK_BUDGET`; the caller's total
    // gets it when the check is over.
    let mut work = 0u64;
    let verdict = match too_complex_with(re, stack, &mut work) {
        None if over_budget(work) => Some(Verdict::Unchecked),
        verdict => verdict,
    };
    spend(total, work);
    verdict
}

fn too_complex_with(re: &Re, stack: Stack, work: &mut u64) -> Option<Verdict> {
    let built = match stack {
        Stack::Es9 | Stack::Es8 => re.build(stack, work),
    };
    let a = match built {
        Ok(a) => a,
        Err(Build::TooComplex) => return Some(Verdict::TooComplex),
        Err(Build::Unknown) => return None,
    };
    if stack == Stack::Es9 {
        return match determinize(a, DETERMINIZE_WORK_LIMIT, work) {
            Ok(_) => Some(Verdict::Ok),
            Err(Determinize::TooComplex) => Some(Verdict::TooComplex),
            Err(Determinize::OverBudget) => None,
        };
    }
    // Lucene 9's CompiledAutomaton: empty and total automata are done (an
    // automaton of no states has an empty language); the rest is
    // determinized, a single string is done, and the rest goes through a
    // recursive finiteness check limited to 1000 levels.
    if is_empty_language(&a) || is_total(&a) {
        return Some(Verdict::Ok);
    }
    let det = match determinize(a, DETERMINIZE_WORK_LIMIT, work) {
        Ok(det) => det,
        Err(Determinize::TooComplex) => return Some(Verdict::TooComplex),
        Err(Determinize::OverBudget) => return None,
    };
    if is_singleton(&det) {
        return Some(Verdict::Ok);
    }
    Some(if finite_check_overflows(&det) {
        Verdict::TooLarge
    } else {
        Verdict::Ok
    })
}

/// Runs of `+`, `*`, and `?` outside classes and quoted strings become one
/// quantifier: the same one when they repeat, otherwise `*`.
/// Elasticsearch does this to each pattern of a `regexp` query.
#[must_use]
pub fn collapse_quantifiers(pattern: &str) -> String {
    let mut out = String::with_capacity(pattern.len());
    let mut chars = pattern.chars().peekable();
    let (mut in_class, mut in_quote, mut prev_quantifier) = (false, false, false);
    while let Some(c) = chars.next() {
        if c == '\\' && chars.peek().is_some() {
            out.push(c);
            out.push(chars.next().unwrap_or_default());
            prev_quantifier = false;
        } else if in_quote {
            out.push(c);
            in_quote = c != '"';
            prev_quantifier = false;
        } else if in_class {
            out.push(c);
            in_class = c != ']';
            prev_quantifier = false;
        } else if matches!(c, '+' | '*' | '?') {
            if prev_quantifier {
                let last = out.pop().unwrap_or(c);
                out.push(if last == c { c } else { '*' });
            } else {
                out.push(c);
                prev_quantifier = true;
            }
        } else {
            in_quote = c == '"';
            in_class = c == '[';
            out.push(c);
            prev_quantifier = false;
        }
    }
    out
}

/// The parsed expression, as Lucene's `RegExp` tree. Not `Clone`, and
/// dropped by a loop: a tree can be a million levels deep before
/// [`Re::depth`] refuses it.
#[derive(Debug)]
enum Re {
    Union(Box<Re>, Box<Re>),
    Concat(Box<Re>, Box<Re>),
    Intersection(Box<Re>, Box<Re>),
    Optional(Box<Re>),
    Repeat(Box<Re>),
    RepeatMin(Box<Re>, u32),
    RepeatMinMax(Box<Re>, u32, u32),
    /// The negated part of `[^...]`.
    Complement(Box<Re>),
    /// `~x`.
    DeprecatedComplement(Box<Re>),
    Char(u32),
    CharRange(u32, u32),
    CharClass(Vec<(u32, u32)>),
    AnyChar,
    Empty,
    Str(Vec<u32>),
    AnyString,
    Automaton(String),
    /// `<n-m>`.
    Interval(Interval),
}

/// A numeric interval's bounds, the smaller first.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
struct Interval {
    min: u32,
    max: u32,
    /// How many digits a number has when both bounds are written with as
    /// many; 0 when they are not, and then any number of zeros may lead.
    digits: usize,
}

impl Re {
    /// The children of a node, left to right.
    fn children(&self) -> [Option<&Re>; 2] {
        match self {
            Re::Union(a, b) | Re::Concat(a, b) | Re::Intersection(a, b) => [Some(a), Some(b)],
            Re::Optional(a)
            | Re::Repeat(a)
            | Re::RepeatMin(a, _)
            | Re::RepeatMinMax(a, _, _)
            | Re::Complement(a)
            | Re::DeprecatedComplement(a) => [Some(a), None],
            _ => [None, None],
        }
    }

    /// The first `<name>` in the expression, left to right (a loop: the
    /// tree's depth is not bounded yet when this runs).
    fn first_automaton_name(&self) -> Option<&str> {
        let mut stack = vec![self];
        while let Some(re) = stack.pop() {
            if let Re::Automaton(name) = re {
                return Some(name);
            }
            let [a, b] = re.children();
            stack.extend(b);
            stack.extend(a);
        }
        None
    }

    /// The levels of operators in [`Re::build`]'s operand tree: a `|` or a
    /// concatenation chain is one level over its leaves ([`Re::leaves`]),
    /// any other operator one level over its children, a character, string
    /// or class none. A loop.
    fn depth(&self) -> usize {
        let mut deepest = 0;
        let mut stack = vec![(self, 0)];
        while let Some((re, level)) = stack.pop() {
            deepest = deepest.max(level);
            match re {
                Re::Union(..) | Re::Concat(..) => {
                    let mut leaves = Vec::new();
                    re.leaves(&mut leaves, matches!(re, Re::Union(..)));
                    stack.extend(leaves.into_iter().map(|l| (l, level + 1)));
                }
                _ => {
                    let [a, b] = re.children();
                    stack.extend(a.into_iter().chain(b).map(|c| (c, level + 1)));
                }
            }
        }
        deepest
    }

    fn is_char_or_string(&self) -> bool {
        matches!(self, Re::Char(_) | Re::Str(_))
    }

    /// The characters of a `Char` or `Str`, taken out of it (no copy: a
    /// long run of literal characters stays linear).
    fn take_string(&mut self) -> Vec<u32> {
        match self {
            Re::Char(c) => vec![*c],
            Re::Str(s) => std::mem::take(s),
            _ => Vec::new(),
        }
    }
}

/// A tree can be as deep as its input is long (`a&a&...`, `a***...`) until
/// [`Re::depth`] refuses it: the children are moved to a stack and dropped
/// one at a time, never recursively.
impl Drop for Re {
    fn drop(&mut self) {
        fn take(re: &mut Re, out: &mut Vec<Re>) {
            match re {
                Re::Union(a, b) | Re::Concat(a, b) | Re::Intersection(a, b) => {
                    out.push(std::mem::replace(&mut **a, Re::Empty));
                    out.push(std::mem::replace(&mut **b, Re::Empty));
                }
                Re::Optional(a)
                | Re::Repeat(a)
                | Re::RepeatMin(a, _)
                | Re::RepeatMinMax(a, _, _)
                | Re::Complement(a)
                | Re::DeprecatedComplement(a) => {
                    out.push(std::mem::replace(&mut **a, Re::Empty));
                }
                _ => {}
            }
        }
        let mut stack = Vec::new();
        take(self, &mut stack);
        while let Some(mut re) = stack.pop() {
            take(&mut re, &mut stack);
        }
    }
}

/// Lucene merges adjacent characters and strings into one string node. The
/// parts are moved, not copied (Lucene builds a new node over the same
/// children; a copy here made a long concatenation quadratic and recursive).
fn make_concatenation(mut e1: Re, mut e2: Re) -> Re {
    if e1.is_char_or_string() && e2.is_char_or_string() {
        let mut s = e1.take_string();
        s.extend(e2.take_string());
        return Re::Str(s);
    }
    if let Re::Concat(_, b) = &mut e1
        && b.is_char_or_string()
        && e2.is_char_or_string()
    {
        let mut s = b.take_string();
        s.extend(e2.take_string());
        **b = Re::Str(s);
        return e1;
    }
    if let Re::Concat(a, _) = &mut e2
        && e1.is_char_or_string()
        && a.is_char_or_string()
    {
        let mut s = e1.take_string();
        s.extend(a.take_string());
        **a = Re::Str(s);
        return e2;
    }
    Re::Concat(Box::new(e1), Box::new(e2))
}

/// `~` applied `tildes` times (Lucene's `complement`, innermost first).
fn complemented(mut e: Re, tildes: usize) -> Re {
    for _ in 0..tildes {
        e = Re::DeprecatedComplement(Box::new(e));
    }
    e
}

/// One level of [`Parser::union`]'s loop: the body, or a group being read.
#[derive(Default)]
struct Level {
    /// The `|` operands so far, folded.
    union: Option<Re>,
    /// The `&` operands of the current `|` operand, folded.
    intersection: Option<Re>,
    /// The concatenation of the current `&` operand.
    concat: Option<Re>,
    /// The `~`s before the group's `(`.
    tildes: usize,
    /// Where the group's `(` is.
    open: usize,
}

impl Level {
    /// A concatenation ends: it becomes the next `&` operand.
    fn end_intersection_operand(&mut self) {
        if let Some(c) = self.concat.take() {
            self.intersection = Some(match self.intersection.take() {
                None => c,
                Some(i) => Re::Intersection(Box::new(i), Box::new(c)),
            });
        }
    }

    /// An intersection ends: it becomes the next `|` operand.
    fn end_union_operand(&mut self) {
        if let Some(i) = self.intersection.take() {
            self.union = Some(match self.union.take() {
                None => i,
                Some(u) => Re::Union(Box::new(u), Box::new(i)),
            });
        }
    }
}

struct ParseError {
    at: usize,
    message: String,
    /// Groups nest deeper than [`MAX_DEPTH`]: not a syntax error, a limit.
    too_deep: bool,
}

type Parsed = Result<Re, ParseError>;

struct Parser<'a> {
    s: &'a [char],
    pos: usize,
    /// Lucene 9 reads `[\x-y]` as a range; Lucene 10 reads the escaped
    /// character on its own.
    lucene9: bool,
}

impl<'a> Parser<'a> {
    fn new(s: &'a [char], stack: Stack) -> Self {
        Self {
            s,
            pos: 0,
            lucene9: stack == Stack::Es8,
        }
    }

    fn err<T>(&self, message: impl Into<String>) -> Result<T, ParseError> {
        Err(ParseError {
            at: self.pos.min(self.s.len()),
            message: message.into(),
            too_deep: false,
        })
    }

    fn more(&self) -> bool {
        self.pos < self.s.len()
    }

    fn peek(&self, set: &str) -> bool {
        self.more() && set.contains(self.s[self.pos])
    }

    fn peek_backslash_or_letter(&self) -> bool {
        self.more() && (self.s[self.pos] == '\\' || self.s[self.pos].is_ascii_alphabetic())
    }

    fn eat(&mut self, c: char) -> bool {
        if self.more() && self.s[self.pos] == c {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn next(&mut self) -> Result<u32, ParseError> {
        if !self.more() {
            return self.err("the expression ends too early");
        }
        let c = self.s[self.pos];
        self.pos += 1;
        Ok(c as u32)
    }

    fn parse(mut self) -> Parsed {
        if self.s.is_empty() {
            return Ok(Re::Str(Vec::new()));
        }
        let e = self.union()?;
        if self.more() {
            return self.err(format!("unexpected `{}`", self.s[self.pos]));
        }
        Ok(e)
    }

    /// `union`, `intersection`, `concatenation`, `repeat` and `complement`
    /// of Lucene's `RegExp` (as this port reads them: `|`, `&` and
    /// concatenation fold to the left), in one loop with an explicit stack of
    /// the groups open around it. Lucene recurses once per group, `~` and
    /// operator; a loop keeps a deep body off the end of a small stack (the
    /// browser module's 1 MB held fewer than 150 groups recursively).
    fn union(&mut self) -> Parsed {
        let mut open: Vec<Level> = Vec::new();
        let mut level = Level::default();
        loop {
            // One `repeat`: `~`s, a character class, a group or a simple
            // atom, then its repetitions.
            let mut tildes = 0;
            while self.eat('~') {
                tildes += 1;
            }
            let mut atom = if self.peek("(") && self.s.get(self.pos + 1).is_none_or(|&c| c != ')') {
                // A group: its own level, closed by `)` below.
                if open.len() >= MAX_DEPTH {
                    return Err(ParseError {
                        at: self.pos,
                        message: format!("groups nest more than {MAX_DEPTH} levels"),
                        too_deep: true,
                    });
                }
                let at = self.pos;
                self.pos += 1;
                open.push(std::mem::replace(
                    &mut level,
                    Level {
                        tildes,
                        open: at,
                        ..Level::default()
                    },
                ));
                continue;
            } else {
                complemented(self.char_class_exp()?, tildes)
            };
            loop {
                atom = self.repetitions(atom)?;
                level.concat = Some(match level.concat.take() {
                    None => atom,
                    Some(e) => make_concatenation(e, atom),
                });
                if self.more() && !self.peek(")|&") {
                    break;
                }
                level.end_intersection_operand();
                if self.eat('&') {
                    break;
                }
                level.end_union_operand();
                if self.eat('|') {
                    break;
                }
                // The level is done: the whole body, or a group.
                let done = level.union.take().unwrap_or(Re::Empty);
                let Some(outer) = open.pop() else {
                    return Ok(done);
                };
                if !self.eat(')') {
                    let message = if self.more() {
                        format!(
                            "expected `)` to close the group opened at position {}",
                            level.open
                        )
                    } else {
                        format!(
                            "the group opened at position {} is never closed",
                            level.open
                        )
                    };
                    return self.err(message);
                }
                atom = complemented(done, level.tildes);
                level = outer;
            }
        }
    }

    /// The `?`, `*`, `+` and `{n,m}` after an atom (`repeat`'s loop).
    fn repetitions(&mut self, mut e: Re) -> Parsed {
        while self.peek("?*+{") {
            if self.eat('?') {
                e = Re::Optional(Box::new(e));
            } else if self.eat('*') {
                e = Re::Repeat(Box::new(e));
            } else if self.eat('+') {
                e = Re::RepeatMin(Box::new(e), 1);
            } else if self.eat('{') {
                let n = self.integer()?.map_or_else(
                    || self.err("`{` must be followed by a number (`{n}`, `{n,}`, or `{n,m}`)"),
                    Ok,
                )?;
                let m = if self.eat(',') {
                    self.integer()?
                } else {
                    Some(n)
                };
                if !self.eat('}') {
                    return self.err("expected `}` to close the repetition");
                }
                e = match m {
                    Some(m) if n > m => {
                        return self.err(format!("repetition `{{{n},{m}}}` is out of order"));
                    }
                    Some(m) => Re::RepeatMinMax(Box::new(e), n, m),
                    None => Re::RepeatMin(Box::new(e), n),
                };
            }
        }
        Ok(e)
    }

    /// Digits for `{n,m}`: `None` when there are none.
    #[expect(
        clippy::cast_sign_loss,
        reason = "`digits` holds ASCII digits only, so `n` is not negative"
    )]
    fn integer(&mut self) -> Result<Option<u32>, ParseError> {
        let start = self.pos;
        while self.peek("0123456789") {
            self.pos += 1;
        }
        if start == self.pos {
            return Ok(None);
        }
        let digits: String = self.s[start..self.pos].iter().collect();
        match digits.parse::<i32>() {
            Ok(n) => Ok(Some(n as u32)),
            Err(_) => self.err(format!("repetition count `{digits}` is too large")),
        }
    }

    fn char_class_exp(&mut self) -> Parsed {
        if !self.eat('[') {
            return self.simple();
        }
        let negate = self.eat('^');
        let mut e = self.char_classes()?;
        if negate {
            e = Re::Intersection(Box::new(Re::AnyChar), Box::new(Re::Complement(Box::new(e))));
        }
        if !self.eat(']') {
            return self.err("expected `]` to close the character class");
        }
        Ok(e)
    }

    fn char_classes(&mut self) -> Parsed {
        let mut ranges: Vec<(u32, u32)> = Vec::new();
        loop {
            if self.lucene9 {
                self.char_class_9(&mut ranges)?;
            } else if self.eat('\\') {
                if self.peek_backslash_or_letter() {
                    self.predefined(&mut ranges)?;
                } else {
                    let c = self.next()?;
                    ranges.push((c, c));
                }
            } else {
                let c = self.char_exp()?;
                if self.eat('-') {
                    let to = self.char_exp()?;
                    ranges.push((c, to));
                } else {
                    ranges.push((c, c));
                }
            }
            // Lucene: `do { ... } while (more() && !peek("]"))`.
            if !self.more() || self.peek("]") {
                break;
            }
        }
        for &(from, to) in &ranges {
            if from > to {
                return self.err(format!(
                    "character range `{}-{}` is out of order",
                    char::from_u32(from).unwrap_or('?'),
                    char::from_u32(to).unwrap_or('?')
                ));
            }
        }
        Ok(match ranges.as_slice() {
            [(a, b)] if a == b => Re::Char(*a),
            [(a, b)] => Re::CharRange(*a, *b),
            _ => Re::CharClass(ranges),
        })
    }

    /// Lucene 9's `parseCharClass`: a predefined class, an escaped
    /// backslash, or a character (escaped or not) that may start a range.
    fn char_class_9(&mut self, ranges: &mut Vec<(u32, u32)>) -> Result<(), ParseError> {
        if self.eat('\\') && self.peek_backslash_or_letter() {
            return self.predefined(ranges);
        }
        let c = self.char_exp()?;
        if self.eat('-') {
            let to = self.char_exp()?;
            if c > to {
                return self.err(format!(
                    "character range `{}-{}` is out of order",
                    char::from_u32(c).unwrap_or('?'),
                    char::from_u32(to).unwrap_or('?')
                ));
            }
            ranges.push((c, to));
        } else {
            ranges.push((c, c));
        }
        Ok(())
    }

    /// `\\`, `\d \D \s \S \w \W`; any other letter is an error.
    #[expect(
        clippy::cast_lossless,
        reason = "u32::from is not const: these ranges are promoted to 'static slices"
    )]
    fn predefined(&mut self, ranges: &mut Vec<(u32, u32)>) -> Result<(), ParseError> {
        let c = self.s[self.pos];
        let (lo, hi) = (MIN_CODE_POINT, MAX_CODE_POINT);
        let set: &[(u32, u32)] = match c {
            '\\' => &[(b'\\' as u32, b'\\' as u32)],
            'd' => &[(b'0' as u32, b'9' as u32)],
            'D' => &[(lo, b'0' as u32 - 1), (b'9' as u32 + 1, hi)],
            's' => &[(9, 10), (13, 13), (32, 32)],
            'S' => &[(lo, 8), (11, 12), (14, 31), (33, hi)],
            'w' => &[(48, 57), (65, 90), (95, 95), (97, 122)],
            'W' => &[(lo, 47), (58, 64), (91, 94), (96, 96), (123, hi)],
            _ => {
                return self.err(format!(
                    "`\\{c}` is not a Lucene regexp escape; only `\\d \\D \\s \\S \\w \\W` and escaped punctuation are"
                ));
            }
        };
        ranges.extend_from_slice(set);
        self.pos += 1;
        Ok(())
    }

    fn simple(&mut self) -> Parsed {
        if self.eat('.') {
            return Ok(Re::AnyChar);
        }
        if self.eat('#') {
            return Ok(Re::Empty);
        }
        if self.eat('@') {
            return Ok(Re::AnyString);
        }
        if self.eat('"') {
            let start = self.pos;
            while self.more() && !self.peek("\"") {
                self.pos += 1;
            }
            if !self.eat('"') {
                self.pos = start - 1;
                return self
                    .err("`\"` starts a quoted literal that is never closed; escape it as `\\\"`");
            }
            return Ok(Re::Str(
                self.s[start..self.pos - 1]
                    .iter()
                    .map(|&c| c as u32)
                    .collect(),
            ));
        }
        // `()`; any other group is [`Parser::union`]'s, which never calls
        // this on a `(` it opens.
        if self.eat('(') {
            if self.eat(')') {
                return Ok(Re::Str(Vec::new()));
            }
            return self.err("expected `)`");
        }
        if self.eat('<') {
            let open = self.pos - 1;
            let start = self.pos;
            while self.more() && !self.peek(">") {
                self.pos += 1;
            }
            if !self.eat('>') {
                self.pos = open;
                return self.err(
                    "`<` starts a numeric interval `<n-m>` that is never closed; escape it as `\\<`",
                );
            }
            let body: String = self.s[start..self.pos - 1].iter().collect();
            return match body.split_once('-') {
                None => Ok(Re::Automaton(body)),
                Some((lo, hi)) => {
                    // Java's lengths: a digit of the basic plane is one unit.
                    let (left, right) = (lo.chars().count(), hi.chars().count());
                    if let (Some(a), Some(b)) = (integer(lo), integer(hi)) {
                        Ok(Re::Interval(Interval {
                            min: a.min(b),
                            max: a.max(b),
                            digits: if left == right { left } else { 0 },
                        }))
                    } else {
                        self.pos = open;
                        self.err(format!(
                            "`<{body}>` is not a numeric interval `<n-m>`; escape `<` as `\\<` for a literal"
                        ))
                    }
                }
            };
        }
        // `\` before a letter is a character class or an error; before
        // anything else it escapes that character.
        if self.eat('\\') {
            if self.peek_backslash_or_letter() {
                let mut ranges = Vec::new();
                self.predefined(&mut ranges)?;
                return Ok(Re::CharClass(ranges));
            }
            return Ok(Re::Char(self.next()?));
        }
        Ok(Re::Char(self.next()?))
    }

    fn char_exp(&mut self) -> Result<u32, ParseError> {
        self.eat('\\');
        self.next()
    }
}

/// A bound of `<n-m>` as Java's `Integer.parseInt` reads it: a `+` or none,
/// then decimal digits of any script in the basic plane. `None` when it is
/// no such number, or is past `i32::MAX`.
fn integer(s: &str) -> Option<u32> {
    let digits = s.strip_prefix('+').unwrap_or(s);
    if digits.is_empty() {
        return None;
    }
    let mut value = 0u32;
    for c in digits.chars() {
        value = value.checked_mul(10)?.checked_add(decimal_digit(c)?)?;
    }
    i32::try_from(value).ok().map(|_| value)
}

/// The value of a decimal digit (Unicode's `Nd`) of the basic plane.
fn decimal_digit(c: char) -> Option<u32> {
    if c.is_ascii() {
        return c.to_digit(10);
    }
    // Each script's ten digits follow one another, from its zero.
    let at = ZEROS.partition_point(|zero| *zero <= c);
    let zero = at.checked_sub(1).and_then(|k| ZEROS.get(k))?;
    let value = u32::from(c) - u32::from(*zero);
    (value < 10).then_some(value)
}

/// The zero of each script's decimal digits past ASCII, in the basic plane
/// (Unicode 15.1).
const ZEROS: [char; 36] = [
    '\u{0660}', '\u{06f0}', '\u{07c0}', '\u{0966}', '\u{09e6}', '\u{0a66}', '\u{0ae6}', '\u{0b66}',
    '\u{0be6}', '\u{0c66}', '\u{0ce6}', '\u{0d66}', '\u{0de6}', '\u{0e50}', '\u{0ed0}', '\u{0f20}',
    '\u{1040}', '\u{1090}', '\u{17e0}', '\u{1810}', '\u{1946}', '\u{19d0}', '\u{1a80}', '\u{1a90}',
    '\u{1b50}', '\u{1bb0}', '\u{1c40}', '\u{1c50}', '\u{a620}', '\u{a8d0}', '\u{a900}', '\u{a9d0}',
    '\u{a9f0}', '\u{aa50}', '\u{abf0}', '\u{ff10}',
];

// ---------------------------------------------------------------------------
// Automata, built the way Lucene builds them (epsilon-free NFAs).
//
// Proved (#2648, docs/internal/proofs.md): every `Automaton` is well formed,
// its type invariant: each transition goes to one of its states on a
// non-empty interval within `0..=MAX_CODE_POINT`, a state's transitions in
// the order of their first code point. `determinize` gives a deterministic
// automaton and `totalize` one each of whose states covers every code point,
// so `minimize_9` indexes nothing out of range, and its refinement indexes
// only states, blocks and cells and numbers each block below `n`. Every loop
// carries a `decreases`.

/// Lucene's default `max_determinized_states`, which `query_string` uses.
#[verus_verify]
pub const DETERMINIZE_WORK_LIMIT: u64 = 10_000;

/// Constructions larger than this are not built; the check then gives no
/// verdict on complexity rather than guessing.
#[verus_verify]
const MAX_STATES: usize = 200_000;

/// `0`, the first of the ten digits.
#[verus_verify]
const ZERO: u32 = 0x30;

/// The first code point.
#[verus_verify]
const MIN_CODE_POINT: u32 = 0;

/// The last code point.
#[verus_verify]
const MAX_CODE_POINT: u32 = 0x0010_FFFF;

/// Work (states and transitions built, state sets visited) one check may
/// spend before it gives up on a complexity verdict. Real rules stay far
/// below it; it bounds pathological input such as `(~a){2805,}`.
///
/// 3 million units, about 30 ms of one construction. Measured (#3952) in the
/// `fuzz` profile on an Apple M5 Ultra core, the fastest of 40 runs of each of
/// 30 bodies and both stacks: 2 to 15 ns a unit, 7 ns over the runs that
/// spend more than a million units, and 11 to 13 ns on the slowest, nested
/// repetitions such as `((((a+)+)+)+)` and the dead-state body of #3797. So
/// 3 million units are 30 ms at 10 ns and 39 ms at 13. The earlier 8 million,
/// documented as 30 ms, were 50 to 100 ms, and a body costs up to three
/// constructions (9.x's two readings and 8.19's): the 121-byte `query_at` input
/// of #3952 spent 14.5 million units, 150 ms natively, and ran past the fuzz
/// target's 2 s once the build was instrumented. A body over the budget is not
/// checked (`Verdict::Unchecked`), never given a wrong verdict.
#[verus_verify]
const WORK_BUDGET: u64 = 3_000_000;

/// Counts `n` more units of the check's work, saturating.
#[verus_verify]
fn spend(work: &mut u64, n: u64) {
    *work = (*work).saturating_add(n);
}

/// Whether the check has done more work than `WORK_BUDGET`.
#[verus_verify]
fn over_budget(work: u64) -> bool {
    work > WORK_BUDGET
}

/// An automaton: per state, whether it accepts and its transitions. Its type
/// invariant is `well_formed`: every automaton built is (#2648).
#[verus_verify]
#[derive(Debug)]
struct Automaton {
    accept: Vec<bool>,
    /// Per state: `(min, max, dest)`, normalized like Lucene's `finishState`.
    trans: Vec<Vec<Edge>>,
}

#[verus_verify]
impl Automaton {
    /// The automaton with no state.
    #[verus_spec(r => ensures r.accept.len() == 0)]
    fn empty() -> Self {
        Automaton {
            accept: Vec::new(),
            trans: Vec::new(),
        }
    }

    #[verus_spec(r => ensures r == self.accept.len(), r == self.trans.len())]
    fn len(&self) -> usize {
        proof! {
            use_type_invariant(self);
        }
        self.accept.len()
    }

    /// This automaton with state `s` accepting exactly when `b`.
    #[verus_spec(r =>
        requires
            s < self.accept.len(),
        ensures
            r.accept@ == self.accept@.update(s as int, b),
            r.trans@ == self.trans@,
    )]
    fn with_accept(self, s: usize, b: bool) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        let mut accept = self.accept;
        let trans = self.trans;
        accept.set(s, b);
        Automaton { accept, trans }
    }

    /// This automaton with one more state, which neither accepts nor has a
    /// transition.
    #[verus_spec(r =>
        ensures
            r.accept@ == self.accept@.push(false),
            r.trans.len() == self.trans.len() + 1,
            forall|s: int| 0 <= s < self.trans.len() ==> #[trigger] r.trans[s]@ == self.trans[s]@,
    )]
    fn with_state(self, work: &mut u64) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        spend(work, 1);
        let mut accept = self.accept;
        let mut trans = self.trans;
        proof_decl! { let ghost before = trans@; }
        accept.push(false);
        trans.push(Vec::new());
        proof! {
            assert forall|s: int| 0 <= s < trans.len() implies edges(
                #[trigger] trans[s]@,
                trans.len() as int,
            ) by {
                if s < trans.len() - 1 {
                    assert(edges(before[s]@, trans.len() - 1));
                }
            }
        }
        Automaton { accept, trans }
    }

    /// This automaton with every state's acceptance negated.
    #[verus_spec(r => ensures r.accept.len() == self.accept.len(), r.trans@ == self.trans@)]
    fn negated(self) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        let mut accept = self.accept;
        let trans = self.trans;
        let n = accept.len();
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant accept.len() == n, decreases n - s))]
        while s < n {
            let flipped = !accept[s];
            accept.set(s, flipped);
            s += 1;
        }
        Automaton { accept, trans }
    }

    /// A copy: the same states and transitions (one allocation per
    /// non-empty table, as `clone` makes).
    #[verus_spec(r =>
        ensures
            r.accept@ == self.accept@,
            r.trans.len() == self.trans.len(),
            forall|s: int| 0 <= s < self.trans.len() ==> #[trigger] r.trans[s]@ == self.trans[s]@,
    )]
    fn copy(&self) -> Self {
        proof! {
            use_type_invariant(self);
        }
        let n = self.trans.len();
        let mut accept: Vec<bool> = Vec::with_capacity(n);
        let mut trans: Vec<Vec<Edge>> = Vec::with_capacity(n);
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == self.trans.len(),
                n == self.accept.len(),
                s <= n,
                accept@ == self.accept@.take(s as int),
                trans.len() == s,
                forall|t: int| 0 <= t < s ==> #[trigger] trans[t]@ == self.trans[t]@,
            decreases n - s,
        ))]
        while s < n {
            let from = &self.trans[s];
            let mut row: Vec<Edge> = Vec::with_capacity(from.len());
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    row@ == from@.take(k as int),
                    k <= from.len(),
                decreases from.len() - k,
            ))]
            while k < from.len() {
                row.push(from[k]);
                k += 1;
            }
            proof! {
                assert(row@ =~= from@);
            }
            accept.push(self.accept[s]);
            trans.push(row);
            proof! {
                assert(accept@ =~= self.accept@.take(s + 1));
            }
            s += 1;
        }
        proof! {
            assert(accept@ =~= self.accept@);
            assert forall|t: int| 0 <= t < n implies edges(#[trigger] trans[t]@, n as int) by {
                assert(trans[t]@ == self.trans[t]@);
            }
            assert forall|t: int| 0 <= t < n implies by_start(#[trigger] trans[t]@) by {
                assert(trans[t]@ == self.trans[t]@);
            }
        }
        Automaton { accept, trans }
    }

    /// The automaton, or no verdict when it is larger than `MAX_STATES` or
    /// the work is over budget.
    fn guard(self, work: u64) -> Built {
        if self.len() > MAX_STATES || over_budget(work) {
            Err(Build::Unknown)
        } else {
            Ok(self)
        }
    }

    /// Whether every state's transitions are `deterministic`.
    #[verus_spec(r => ensures r == self.is_det())]
    fn is_deterministic(&self) -> bool {
        proof! {
            use_type_invariant(self);
        }
        let n = self.trans.len();
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == self.trans.len(),
                forall|t: int| 0 <= t < s ==> deterministic(#[trigger] self.trans[t]@),
            decreases n - s,
        ))]
        while s < n {
            let ts = &self.trans[s];
            let mut k = 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    1 <= k,
                    s < n,
                    n == self.trans.len(),
                    ts@ == self.trans[s as int]@,
                    forall|j: int| 0 <= j && j + 1 < k && j + 1 < ts.len() ==> #[trigger] ts@[j].1
                        < ts@[j + 1].0,
                decreases ts.len() - k,
            ))]
            while k < ts.len() {
                if ts[k].0 <= ts[k - 1].1 {
                    proof! {
                        let j = k - 1;
                        assert(!(ts@[j].1 < ts@[j + 1].0));
                        assert(!deterministic(self.trans[s as int]@));
                    }
                    return false;
                }
                k += 1;
            }
            s += 1;
        }
        true
    }
}

/// Why no automaton was built: `TooComplex` is Lucene's refusal, `Unknown`
/// no verdict (too large to build here, or over the work budget).
#[verus_verify]
enum Build {
    TooComplex,
    Unknown,
}

/// An automaton being built: states and transitions are added in any order,
/// and `finish` normalizes it into an `Automaton`.
#[verus_verify]
struct Builder {
    accept: Vec<bool>,
    trans: Vec<Vec<Edge>>,
}

#[verus_verify]
impl Builder {
    #[verus_spec(r => ensures r.ok(), r.accept.len() == 0)]
    fn new() -> Self {
        Builder {
            accept: Vec::new(),
            trans: Vec::new(),
        }
    }

    #[verus_spec(r =>
        requires
            self.ok(),
        ensures
            r == self.accept.len(),
            r == self.trans.len(),
    )]
    fn len(&self) -> usize {
        self.accept.len()
    }

    /// A new state, which neither accepts nor has a transition.
    #[verus_spec(r =>
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            r == old(self).accept.len(),
            final(self).accept@ == old(self).accept@.push(false),
            final(self).trans.len() == old(self).trans.len() + 1,
            forall|s: int|
                0 <= s < old(self).trans.len() ==> #[trigger] final(self).trans[s]@ == old(
                    self,
                ).trans[s]@,
            final(self).trans[r as int]@.len() == 0,
    )]
    fn create_state(&mut self, work: &mut u64) -> usize {
        spend(work, 1);
        self.accept.push(false);
        self.trans.push(Vec::new());
        proof! {
            let n = self.trans.len() as int;
            assert forall|s: int| 0 <= s < n implies edges(#[trigger] self.trans[s]@, n) by {
                if s < n - 1 {
                    assert(edges(old(self).trans[s]@, n - 1));
                }
            }
        }
        self.accept.len() - 1
    }

    /// State `s` accepts exactly when `b`.
    #[verus_spec(
        requires
            old(self).ok(),
            s < old(self).accept.len(),
        ensures
            final(self).ok(),
            final(self).accept@ == old(self).accept@.update(s as int, b),
            final(self).trans@ == old(self).trans@,
    )]
    fn set_accept(&mut self, s: usize, b: bool) {
        self.accept.set(s, b);
    }

    /// A transition from `from` to `to` on `min..=max`.
    #[verus_spec(
        requires
            old(self).ok(),
            from < old(self).trans.len(),
            to < old(self).trans.len(),
            min <= max <= MAX_CODE_POINT,
        ensures
            final(self).ok(),
            final(self).accept@ == old(self).accept@,
            final(self).trans.len() == old(self).trans.len(),
            final(self).trans[from as int]@ == old(self).trans[from as int]@.push((min, max, to)),
            forall|s: int|
                0 <= s < old(self).trans.len() && s != from ==> #[trigger] final(self).trans[s]@
                    == old(self).trans[s]@,
    )]
    fn add(&mut self, from: usize, to: usize, min: u32, max: u32, work: &mut u64) {
        spend(work, 1);
        self.trans[from].push((min, max, to));
        proof! {
            let n = self.trans.len() as int;
            assert forall|s: int| 0 <= s < n implies edges(#[trigger] self.trans[s]@, n) by {
                assert(edges(old(self).trans[s]@, n));
            }
        };
    }

    /// Lucene's `copy`: append `other`'s states and transitions.
    #[verus_spec(
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).accept.len() == old(self).accept.len() + other.accept.len(),
    )]
    fn copy_from(&mut self, other: &Automaton, work: &mut u64) {
        proof! {
            use_type_invariant(other);
        }
        let offset = self.len();
        let n = other.len();
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ok(),
                n == other.accept.len(),
                n == other.trans.len(),
                s <= n,
                self.accept.len() == offset + s,
            decreases n - s,
        ))]
        while s < n {
            let t = self.create_state(work);
            self.set_accept(t, other.accept[s]);
            s += 1;
        }
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ok(),
                well_formed(other.accept@, other.trans@),
                n == other.trans.len(),
                self.accept.len() == offset + n,
            decreases n - s,
        ))]
        while s < n {
            let ts = &other.trans[s];
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.ok(),
                    s < n,
                    ts@ == other.trans[s as int]@,
                    edges(ts@, n as int),
                    self.accept.len() == offset + n,
                decreases ts.len() - k,
            ))]
            while k < ts.len() {
                let (min, max, d) = ts[k];
                proof! {
                    assert(edge(ts@[k as int], n as int));
                }
                self.add(offset + s, offset + d, min, max, work);
                k += 1;
            }
            s += 1;
        }
    }

    /// Copy `dest`'s transitions (and acceptance) onto `source`.
    #[verus_spec(
        requires
            old(self).ok(),
            source < old(self).accept.len(),
        ensures
            final(self).ok(),
            final(self).accept.len() == old(self).accept.len(),
    )]
    fn add_epsilon(&mut self, source: usize, dest: usize, work: &mut u64) {
        if dest >= self.len() {
            return;
        }
        let count = self.trans[dest].len();
        proof_decl! { let ghost orig = self.trans[dest as int]@; }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ok(),
                self.accept.len() == old(self).accept.len(),
                source < self.accept.len(),
                dest < self.accept.len(),
                k <= count,
                count == orig.len(),
                self.trans[dest as int]@.len() >= count,
                forall|j: int| 0 <= j < count ==> #[trigger] self.trans[dest as int]@[j] == orig[j],
            decreases count - k,
        ))]
        while k < count {
            let (min, max, d) = self.trans[dest][k];
            proof! {
                assert(edge(self.trans[dest as int]@[k as int], self.trans.len() as int));
            }
            self.add(source, d, min, max, work);
            k += 1;
        }
        if self.accept[dest] {
            self.set_accept(source, true);
        }
    }

    /// The builder, or no verdict when it is larger than `MAX_STATES` or the
    /// work is over budget.
    #[verus_spec(r => ensures r matches Ok(b) ==> b == self)]
    fn guard(self, work: u64) -> Result<Builder, Build> {
        if self.accept.len() > MAX_STATES || over_budget(work) {
            Err(Build::Unknown)
        } else {
            Ok(self)
        }
    }

    /// The units of work `finish` counts: every transition, saturating.
    fn transitions(&self) -> u64 {
        let mut total = 0u64;
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases self.trans.len() - s))]
        while s < self.trans.len() {
            total = total.saturating_add(self.trans[s].len() as u64);
            s += 1;
        }
        total
    }

    /// `finish` for states whose transitions are already `deterministic`:
    /// the merge alone, which gives what `finish` gives on them (sorted by
    /// their first code point and disjoint, two ranges to one state touch
    /// only when next to each other), deterministic. A tiling stays one.
    #[verus_spec(r =>
        requires
            self.ok(),
            forall|s: int| 0 <= s < self.trans.len() ==> raw_det(#[trigger] self.trans[s]@,
                self.trans.len() as int),
        ensures
            r.accept@ == self.accept@,
            r.trans.len() == self.trans.len(),
            r.is_det(),
            (forall|s: int| 0 <= s < self.trans.len() ==> tiles(#[trigger] self.trans[s]@))
                ==> r.is_total(),
    )]
    fn finish_det(self, work: &mut u64) -> Automaton {
        spend(work, self.transitions());
        proof_decl! { let ghost orig = self.trans@; }
        let accept = self.accept;
        let mut trans = self.trans;
        let n = trans.len();
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == trans.len(),
                n == accept.len(),
                n == orig.len(),
                forall|t: int| 0 <= t < n ==> raw_det(#[trigger] orig[t]@, n as int),
                forall|t: int| s <= t < n ==> #[trigger] trans[t]@ == orig[t]@,
                forall|t: int| 0 <= t < s ==> merged_det(orig[t]@, #[trigger] trans[t]@, n as int),
            decreases n - s,
        ))]
        while s < n {
            proof! {
                assert(raw_det(orig[s as int]@, n as int));
            }
            proof_decl! { let ghost before = trans@; }
            proof_with! { Ghost(n as int) }
            let merged = merge_runs(&trans[s]);
            trans.set(s, merged);
            proof! {
                assert forall|t: int| s < t < n implies #[trigger] trans[t]@ == orig[t]@ by {
                    assert(trans[t]@ == before[t]@);
                }
                assert forall|t: int| 0 <= t < s + 1 implies merged_det(
                    orig[t]@,
                    #[trigger] trans[t]@,
                    n as int,
                ) by {
                    if t < s {
                        assert(trans[t]@ == before[t]@);
                    }
                }
            }
            s += 1;
        }
        proof! {
            assert forall|t: int| 0 <= t < n implies edges(#[trigger] trans[t]@, n as int) by {
                assert(merged_det(orig[t]@, trans[t]@, n as int));
            }
            assert forall|t: int| 0 <= t < n implies by_start(#[trigger] trans[t]@) by {
                assert(merged_det(orig[t]@, trans[t]@, n as int));
            }
        }
        let r = Automaton { accept, trans };
        proof! {
            assert forall|t: int| 0 <= t < n implies deterministic(#[trigger] r.trans[t]@) by {
                assert(merged_det(orig[t]@, r.trans[t]@, n as int));
            }
            if forall|t: int| 0 <= t < n ==> tiles(#[trigger] orig[t]@) {
                assert forall|t: int| 0 <= t < n implies tiles(#[trigger] r.trans[t]@) by {
                    assert(merged_det(orig[t]@, r.trans[t]@, n as int));
                    assert(tiles(orig[t]@));
                }
            }
        }
        r
    }
}

/// `finish_state` for transitions already `deterministic`: touching ranges
/// to the same state merged, nothing sorted. They stay deterministic, and a
/// tiling stays one.
#[verus_spec(r =>
    with
        Ghost(n): Ghost<int>
    requires
        raw_det(ts@, n),
    ensures
        merged_det(ts@, r@, n),
)]
fn merge_runs(ts: &[Edge]) -> Vec<Edge> {
    let mut merged: Vec<Edge> = Vec::with_capacity(ts.len());
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            edges(ts@, n),
            deterministic(ts@),
            k <= ts.len(),
            edges(merged@, n),
            deterministic(merged@),
            (merged.len() > 0) == (k > 0),
            k > 0 ==> merged@[merged.len() - 1].1 == ts@[k - 1].1,
            k > 0 ==> merged@[0].0 == ts@[0].0,
            tiles(ts@) ==> forall|j: int| #![trigger merged@[j]] 0 <= j && j + 1 < merged.len()
                ==> merged@[j + 1].0 == merged@[j].1 + 1,
        decreases ts.len() - k,
    ))]
    while k < ts.len() {
        let (min, max, d) = ts[k];
        proof! {
            assert(edge(ts@[k as int], n));
            if k > 0 {
                assert(ts@[k - 1].1 < ts@[k as int].0);
            }
        }
        let last = merged.len();
        let mut joined = false;
        if last > 0 {
            let (lmin, lmax, ld) = merged[last - 1];
            if ld == d && min <= lmax + 1 {
                merged.set(last - 1, (lmin, lmax.max(max), ld));
                joined = true;
            }
        }
        if !joined {
            merged.push((min, max, d));
            proof! {
                if tiles(ts@) && k > 0 {
                    assert(ts@[k as int].0 == ts@[k - 1].1 + 1);
                }
            };
        }
        k += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < merged@.len() implies (#[trigger] merged@[j]).0
            <= merged@[j].1 by {
            assert(edge(merged@[j], n));
        }
        lemma_det_by_start(merged@);
        if tiles(ts@) {
            assert(merged@[merged.len() - 1].1 == MAX_CODE_POINT);
        }
    }
    merged
}

/// A hash table, read as the map it is. Trusted (docs/internal/proofs.md):
/// `std::collections::HashMap` finds what was stored under an equal key,
/// and `len` is its number of keys. Hashed with foldhash, not SipHash: the
/// keys are state numbers and sets of them, and the product and subset
/// constructions look one up for every transition they build (#3565).
#[verus_verify(external_body, reject_recursive_types(K), reject_recursive_types(V))]
struct Table<K, V> {
    map: foldhash::HashMap<K, V>,
}

#[verus_verify]
impl<K: std::hash::Hash + Eq, V: Copy> Table<K, V> {
    /// An empty table.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == Map::<K, V>::empty())]
    fn new() -> Self {
        Table {
            map: foldhash::HashMap::default(),
        }
    }

    /// The value stored under `k`, if any.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == if self@.contains_key(*k) {
                Some(self@[*k])
            } else {
                None::<V>
            },
    )]
    fn get(&self, k: &K) -> Option<V> {
        self.map.get(k).copied()
    }

    /// Store `v` under `k`.
    #[verus_verify(external_body)]
    #[verus_spec(ensures final(self)@ == old(self)@.insert(k, v))]
    fn insert(&mut self, k: K, v: V) {
        self.map.insert(k, v);
    }
}

#[verus_verify]
impl Table<Vec<usize>, usize> {
    /// The value stored under the set `k`, if any: a look-up by slice,
    /// which allocates no key.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Some(q) ==> exists|key: Vec<usize>|
                #[trigger] self@.contains_key(key) && self@[key] == q,
    )]
    fn get_set(&self, k: &[usize]) -> Option<usize> {
        self.map.get(k).copied()
    }
}

/// `slice::binary_search` on a strictly increasing `v`: `Ok` where `x` is,
/// or `Err` where it would go (the one index each gives).
#[verus_spec(r =>
    requires
        ascending(v@),
    ensures
        r matches Ok(i) ==> i < v.len() && v@[i as int] == x,
        r matches Err(i) ==> i <= v.len() && (forall|j: int| 0 <= j < i ==> #[trigger] v@[j] < x)
            && (forall|j: int| i <= j < v.len() ==> #[trigger] v@[j] > x),
)]
fn search(v: &[usize], x: usize) -> Result<usize, usize> {
    let mut lo = 0;
    let mut hi = v.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hi <= v.len(),
            lo <= hi,
            ascending(v@),
            forall|j: int| 0 <= j < lo ==> #[trigger] v@[j] < x,
            forall|j: int| hi <= j < v.len() ==> #[trigger] v@[j] > x,
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match v[mid].cmp(&x) {
            std::cmp::Ordering::Less => {
                proof! {
                    assert forall|j: int| 0 <= j < mid + 1 implies #[trigger] v@[j] < x by {
                        if j < mid {
                            assert(v@[j] < v@[mid as int]);
                        }
                    }
                }
                lo = mid + 1;
            }
            std::cmp::Ordering::Greater => {
                proof! {
                    assert forall|j: int| mid <= j < v.len() implies #[trigger] v@[j] > x by {
                        if j > mid {
                            assert(v@[mid as int] < v@[j]);
                        }
                    }
                }
                hi = mid;
            }
            std::cmp::Ordering::Equal => return Ok(mid),
        }
    }
    Err(lo)
}

/// `remap_spec`, by binary search.
#[verus_spec(r =>
    requires
        merge_set(c@),
    ensures
        r as int == remap_spec(c@, s as int),
        r <= s,
)]
fn remap(c: &[usize], s: usize) -> usize {
    match search(c, s) {
        Ok(_i) => {
            proof! {
                let i = _i;
                assert forall|j: int| 0 <= j < i implies #[trigger] c@[j] < s by {
                    assert(c@[j] < c@[i as int]);
                }
                assert forall|j: int| i <= j < c.len() implies #[trigger] c@[j] >= s by {
                    if j > i {
                        assert(c@[i as int] < c@[j]);
                    }
                }
                lemma_below(c@, s as int, i as int);
                if i > 0 {
                    assert(c@[0] < c@[i as int]);
                }
            }
            c[0]
        }
        Err(i) => {
            proof! {
                lemma_below(c@, s as int, i as int);
            }
            if i <= 1 {
                s
            } else {
                proof! {
                    assert(c@[i - 1] < s);
                    assert(i - 1 <= c@[i - 1]);
                }
                s - (i - 1)
            }
        }
    }
}

#[verus_spec(r => ensures r.accept.len() == 0)]
fn make_empty() -> Automaton {
    Automaton::empty()
}

/// The automaton of the empty string: one accepting state.
#[verus_spec(r => ensures r.accept.len() == 1)]
fn make_empty_string(work: &mut u64) -> Automaton {
    spend(work, 1);
    let mut accept: Vec<bool> = Vec::new();
    let mut trans: Vec<Vec<Edge>> = Vec::new();
    accept.push(true);
    trans.push(Vec::new());
    proof! {
        assert(edges(trans[0]@, 1));
    }
    Automaton { accept, trans }
}

/// One character of `ranges`; no verdict on a range the parser never
/// makes (empty, or past the last code point).
#[verus_verify]
fn make_class(ranges: &[(u32, u32)], work: &mut u64) -> Built {
    if ranges.is_empty() {
        return Ok(make_empty());
    }
    let mut b = Builder::new();
    let s1 = b.create_state(work);
    let s2 = b.create_state(work);
    b.set_accept(s2, true);
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            b.accept.len() == 2,
            s1 == 0,
            s2 == 1,
        decreases ranges.len() - k,
    ))]
    while k < ranges.len() {
        let (min, max) = ranges[k];
        if min > max || max > MAX_CODE_POINT {
            return Err(Build::Unknown);
        }
        b.add(s1, s2, min, max, work);
        k += 1;
    }
    Ok(b.finish(work))
}

/// The string `s`; no verdict past `MAX_STATES` characters (the guard's
/// verdict on it) or on a value past the last code point.
#[verus_verify]
fn make_string(s: &[u32], work: &mut u64) -> Built {
    if s.len() >= MAX_STATES {
        return Err(Build::Unknown);
    }
    let mut b = Builder::new();
    let mut last = b.create_state(work);
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            b.accept.len() == k + 1,
            last == k,
            s.len() < MAX_STATES,
        decreases s.len() - k,
    ))]
    while k < s.len() {
        let c = s[k];
        if c > MAX_CODE_POINT {
            return Err(Build::Unknown);
        }
        let next = b.create_state(work);
        b.add(last, next, c, c, work);
        last = next;
        k += 1;
    }
    b.set_accept(last, true);
    Ok(b.finish(work))
}

/// Every string: one accepting state with a loop on every code point.
#[verus_verify]
fn make_any_string(work: &mut u64) -> Automaton {
    let mut b = Builder::new();
    let s = b.create_state(work);
    b.set_accept(s, true);
    b.add(s, s, MIN_CODE_POINT, MAX_CODE_POINT, work);
    b.finish(work)
}

/// The decimal digits of `n`, the last first: `width` of them, or as many as
/// it has when `width` is 0.
#[verus_spec(r =>
    ensures
        width > 0 ==> r.len() == width,
        width == 0 ==> r.len() > 0,
        forall|k: int| 0 <= k < r.len() ==> #[trigger] r@[k] <= 9,
)]
fn digits_of(n: u32, width: usize) -> Vec<u32> {
    let mut left = n;
    let mut out: Vec<u32> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            width > 0 ==> out.len() <= width,
            forall|k: int| 0 <= k < out.len() ==> #[trigger] out@[k] <= 9,
        decreases
            if width > 0 {
                width - out.len()
            } else {
                left + if out.len() == 0 {
                    1int
                } else {
                    0
                }
            },
    ))]
    while (width > 0 && out.len() < width) || (width == 0 && (left > 0 || out.is_empty())) {
        out.push(left % 10);
        left /= 10;
    }
    out
}

/// A state that accepts any `count` digits after it.
#[verus_spec(r =>
    requires
        old(b).ok(),
    ensures
        final(b).ok(),
        old(b).accept.len() <= r < final(b).accept.len(),
)]
fn any_digits(b: &mut Builder, count: usize, work: &mut u64) -> usize {
    let mut s = b.create_state(work);
    b.set_accept(s, true);
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            old(b).accept.len() <= s < b.accept.len(),
        decreases count - k,
    ))]
    while k < count {
        let t = b.create_state(work);
        b.add(t, s, ZERO, ZERO + 9, work);
        s = t;
        k += 1;
    }
    s
}

/// A state that accepts the numbers of `len` digits from `x`'s last `len` up
/// (`lower`), or down (Lucene's `atLeast` and `atMost`). The states with only
/// zeros of `x` before them, which have `zeros` or more digits after them,
/// are where a number may start (their transitions become the initial state's).
#[verus_spec(r =>
    requires
        old(b).ok(),
        old(b).accept.len() > 0,
        len <= x.len(),
        forall|k: int| 0 <= k < x.len() ==> #[trigger] x@[k] <= 9,
    ensures
        final(b).ok(),
        old(b).accept.len() <= r < final(b).accept.len(),
)]
fn bounded(
    b: &mut Builder,
    x: &[u32],
    len: usize,
    lower: bool,
    zeros: usize,
    work: &mut u64,
) -> usize {
    let mut s = b.create_state(work);
    b.set_accept(s, true);
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            0 < old(b).accept.len() <= s < b.accept.len(),
            k <= len <= x.len(),
            forall|j: int| 0 <= j < x.len() ==> #[trigger] x@[j] <= 9,
        decreases len - k,
    ))]
    while k < len {
        let digit = x[k];
        proof! {
            assert(x@[k as int] <= 9);
        }
        let t = b.create_state(work);
        b.add(t, s, ZERO + digit, ZERO + digit, work);
        if lower && digit < 9 {
            let any = any_digits(b, k, work);
            b.add(t, any, ZERO + digit + 1, ZERO + 9, work);
        } else if !lower && digit > 0 {
            let any = any_digits(b, k, work);
            b.add(t, any, ZERO, ZERO + digit - 1, work);
        }
        k += 1;
        if k >= zeros {
            b.add_epsilon(0, t, work);
        }
        s = t;
    }
    s
}

/// The numbers of `interval` (Lucene's `Automata.makeDecimalInterval`, state
/// for state: what a repetition of it costs to determinize depends on them).
/// Its states grow with the digits written: a bound has at most ten after its
/// leading zeros, which the bounds share.
#[verus_verify]
fn make_interval(interval: Interval, work: &mut u64) -> Built {
    let fixed = interval.digits > 0;
    let y = digits_of(interval.max, interval.digits);
    let width = y.len();
    let x = digits_of(interval.min, width);
    // How many digits of `x` are left without its leading zeros.
    let mut zeros = width;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant zeros <= x.len(), decreases zeros))]
    while zeros > 0 && x[zeros - 1] == 0 {
        zeros -= 1;
    }
    let mut b = Builder::new();
    let first = b.create_state(work);
    if fixed {
        zeros = usize::MAX;
    } else {
        b.add(first, first, ZERO, ZERO, work);
    }
    // The digits the bounds share, from the first.
    let mut k = width;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= width,
            width == x.len(),
            width == y.len(),
        decreases k,
    ))]
    while k > 0 && x[k - 1] == y[k - 1] {
        k -= 1;
    }
    let mut s;
    if k == 0 {
        s = b.create_state(work);
        b.set_accept(s, true);
    } else {
        let (low, high) = (x[k - 1], y[k - 1]);
        // Never of `min <= max`.
        if low > high {
            return Err(Build::Unknown);
        }
        s = b.create_state(work);
        let from = bounded(&mut b, &x, k - 1, true, zeros, work);
        b.add(s, from, ZERO + low, ZERO + low, work);
        let to = bounded(&mut b, &y, k - 1, false, usize::MAX, work);
        b.add(s, to, ZERO + high, ZERO + high, work);
        if low + 1 < high {
            let any = any_digits(&mut b, k - 1, work);
            b.add(s, any, ZERO + low + 1, ZERO + high - 1, work);
        }
        if k >= zeros {
            b.add_epsilon(first, s, work);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            first == 0,
            s < b.accept.len(),
            k <= width,
            width == x.len(),
            forall|j: int| 0 <= j < x.len() ==> #[trigger] x@[j] <= 9,
        decreases width - k,
    ))]
    while k < width {
        let digit = x[k];
        let t = b.create_state(work);
        b.add(t, s, ZERO + digit, ZERO + digit, work);
        s = t;
        k += 1;
        if k >= zeros {
            b.add_epsilon(first, s, work);
        }
    }
    if fixed {
        // Lucene starts at `s` itself: the state `first` stands for goes.
        b.add_epsilon(first, s, work);
        let a = b.finish(work);
        return Ok(remove_dead_states(a, work));
    }
    Ok(b.finish(work))
}

/// The states the initial state reaches.
#[verus_spec(live => ensures live.len() == a.accept.len())]
fn reachable_from_initial(a: &Automaton) -> Vec<bool> {
    proof! {
        use_type_invariant(a);
    }
    let n = a.len();
    let mut live: Vec<bool> = vec![false; n];
    if n == 0 {
        return live;
    }
    let mut stack: Vec<usize> = Vec::with_capacity(1);
    stack.push(0);
    live.set(0, true);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            live.len() == n,
            n == a.trans.len(),
            n == a.accept.len(),
            well_formed(a.accept@, a.trans@),
            forall|j: int| 0 <= j < stack.len() ==> #[trigger] stack@[j] < n,
        decreases n - trues(live@), stack.len(),
    ))]
    while let Some(s) = stack.pop() {
        proof_decl! { let ghost t0 = trues(live@); }
        proof_decl! { let ghost st0 = stack.len(); }
        let ts = &a.trans[s];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                live.len() == n,
                ts@ == a.trans[s as int]@,
                edges(ts@, n as int),
                stack.len() >= st0,
                trues(live@) >= t0 + (stack.len() - st0),
                forall|j: int| 0 <= j < stack.len() ==> #[trigger] stack@[j] < n,
            decreases ts.len() - k,
        ))]
        while k < ts.len() {
            let d = ts[k].2;
            proof! {
                assert(edge(ts@[k as int], n as int));
            }
            if !live[d] {
                proof! {
                    lemma_trues_set(live@, d as int);
                }
                live.set(d, true);
                stack.push(d);
            }
            k += 1;
        }
        proof! {
            lemma_trues_bound(live@);
        };
    }
    live
}

/// The states that reach an accepting state.
#[expect(
    clippy::too_many_lines,
    reason = "three loops: the reverse edges, the accepting states, the walk back"
)]
#[verus_spec(live => ensures live.len() == a.accept.len())]
fn reaching_accept(a: &Automaton) -> Vec<bool> {
    proof! {
        use_type_invariant(a);
    }
    let n = a.len();
    let mut rev: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rev.len() == s,
            s <= n,
            forall|d: int, j: int| 0 <= d < rev.len() && 0 <= j < rev[d]@.len() ==>
                #[trigger] rev[d]@[j] < n,
        decreases n - s,
    ))]
    while s < n {
        rev.push(Vec::new());
        s += 1;
    }
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rev.len() == n,
            n == a.trans.len(),
            n == a.accept.len(),
            well_formed(a.accept@, a.trans@),
            forall|d: int, j: int| 0 <= d < rev.len() && 0 <= j < rev[d]@.len() ==>
                #[trigger] rev[d]@[j] < n,
        decreases n - s,
    ))]
    while s < n {
        let ts = &a.trans[s];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                rev.len() == n,
                s < n,
                ts@ == a.trans[s as int]@,
                edges(ts@, n as int),
                forall|d: int, j: int| 0 <= d < rev.len() && 0 <= j < rev[d]@.len() ==>
                    #[trigger] rev[d]@[j] < n,
            decreases ts.len() - k,
        ))]
        while k < ts.len() {
            let d = ts[k].2;
            proof! {
                assert(edge(ts@[k as int], n as int));
            }
            proof_decl! { let ghost before = rev@; }
            rev[d].push(s);
            proof! {
                assert forall|e: int, j: int| 0 <= e < rev.len() && 0 <= j < rev[e]@.len() implies
                    #[trigger] rev[e]@[j] < n by {
                    if e != d {
                        assert(rev[e]@ == before[e]@);
                    } else if j < before[e]@.len() {
                        assert(rev[e]@[j] == before[e]@[j]);
                    }
                }
            }
            k += 1;
        }
        s += 1;
    }
    let mut live = a.accept.clone();
    let mut stack: Vec<usize> = Vec::new();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.accept.len(),
            forall|j: int| 0 <= j < stack.len() ==> #[trigger] stack@[j] < n,
        decreases n - s,
    ))]
    while s < n {
        if a.accept[s] {
            stack.push(s);
        }
        s += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            live.len() == n,
            rev.len() == n,
            forall|d: int, j: int| 0 <= d < rev.len() && 0 <= j < rev[d]@.len() ==>
                #[trigger] rev[d]@[j] < n,
            forall|j: int| 0 <= j < stack.len() ==> #[trigger] stack@[j] < n,
        decreases n - trues(live@), stack.len(),
    ))]
    while let Some(s) = stack.pop() {
        proof_decl! { let ghost t0 = trues(live@); }
        proof_decl! { let ghost st0 = stack.len(); }
        let ps = &rev[s];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                live.len() == n,
                ps@ == rev[s as int]@,
                s < n,
                rev.len() == n,
                forall|d: int, j: int| 0 <= d < rev.len() && 0 <= j < rev[d]@.len() ==>
                    #[trigger] rev[d]@[j] < n,
                stack.len() >= st0,
                trues(live@) >= t0 + (stack.len() - st0),
                forall|j: int| 0 <= j < stack.len() ==> #[trigger] stack@[j] < n,
            decreases ps.len() - k,
        ))]
        while k < ps.len() {
            let p = ps[k];
            proof! {
                assert(rev[s as int]@[k as int] < n);
            }
            if !live[p] {
                proof! {
                    lemma_trues_set(live@, p as int);
                }
                live.set(p, true);
                stack.push(p);
            }
            k += 1;
        }
        proof! {
            lemma_trues_bound(live@);
        };
    }
    live
}

/// `a` without the states the initial state does not reach or that reach
/// no accepting state.
#[verus_verify]
fn remove_dead_states(a: Automaton, work: &mut u64) -> Automaton {
    match live_states(&a) {
        None => a,
        Some(live) => keep_live(a, live, work),
    }
}

/// `b` finished; no verdict when counting its transitions would put the work over
/// budget, as the caller's `guard` then gives none and sorting them costs as much
/// again.
#[verus_spec(
    requires
        b.ok(),
)]
fn finish_in_budget(b: Builder, work: &mut u64) -> Built {
    if over_budget(work.saturating_add(b.transitions())) {
        return Err(out_of_budget(work));
    }
    Ok(b.finish(work))
}

/// [`remove_dead_states`]; no verdict when building the live states again would
/// put the work over budget. A product of 73,917 states and 1.9 million
/// transitions spent 3.9 million units past the budget there, more than half the
/// time of its check (#3797).
#[verus_verify]
fn remove_dead_in_budget(a: Automaton, work: &mut u64) -> Built {
    let Some(live) = live_states(&a) else {
        return Ok(a);
    };
    if over_budget(work.saturating_add(keep_live_cost(&a, live.as_slice()))) {
        return Err(out_of_budget(work));
    }
    Ok(keep_live(a, live, work))
}

/// No verdict, for a step that would put the work over budget: `work` says so,
/// so that the verdict is `Unchecked`.
#[verus_verify]
fn out_of_budget(work: &mut u64) -> Build {
    if *work <= WORK_BUDGET {
        *work = WORK_BUDGET + 1;
    }
    Build::Unknown
}

/// Which states of `a` the initial state reaches and reach an accepting
/// state, or `None` when every state does: what [`remove_dead_states`] keeps.
/// It spends no work.
#[verus_spec(r => ensures r matches Some(live) ==> live.len() == a.accept.len())]
fn live_states(a: &Automaton) -> Option<Vec<bool>> {
    proof! {
        use_type_invariant(a);
    }
    let from = reachable_from_initial(a);
    let to = reaching_accept(a);
    let n = a.len();
    let mut live: Vec<bool> = Vec::with_capacity(n);
    let mut all = true;
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            live.len() == s,
            s <= n,
            from.len() == n,
            to.len() == n,
        decreases n - s,
    ))]
    while s < n {
        let l = from[s] && to[s];
        live.push(l);
        if !l {
            all = false;
        }
        s += 1;
    }
    if all { None } else { Some(live) }
}

/// The work [`keep_live`] spends on `a` and `live`: a state for each live
/// state, and for each transition between two live states one unit to add it
/// and one when `finish` counts it. Counting it spends nothing.
#[verus_spec(requires live@.len() == a.accept.len())]
fn keep_live_cost(a: &Automaton, live: &[bool]) -> u64 {
    proof! {
        use_type_invariant(a);
    }
    let n = a.len();
    let mut cost = 0u64;
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.trans.len(),
            live@.len() == n,
            s <= n,
            well_formed(a.accept@, a.trans@),
        decreases n - s,
    ))]
    while s < n {
        if live[s] {
            cost = cost.saturating_add(1);
            let ts = &a.trans[s];
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s < n,
                    live@.len() == n,
                    ts@ == a.trans[s as int]@,
                    edges(ts@, n as int),
                decreases ts.len() - k,
            ))]
            while k < ts.len() {
                let (_, _, d) = ts[k];
                proof! {
                    assert(edge(ts@[k as int], n as int));
                }
                if live[d] {
                    cost = cost.saturating_add(2);
                }
                k += 1;
            }
        }
        s += 1;
    }
    cost
}

/// `a` with only the states `live` marks, renumbered in order.
#[verus_spec(requires live.len() == a.accept.len())]
fn keep_live(a: Automaton, live: Vec<bool>, work: &mut u64) -> Automaton {
    proof! {
        use_type_invariant(&a);
    }
    let n = a.len();
    let mut map: Vec<usize> = vec![usize::MAX; n];
    let mut out = Builder::new();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.ok(),
            map.len() == n,
            live.len() == n,
            n == a.accept.len(),
            s <= n,
            forall|t: int| 0 <= t < s && live[t] ==> #[trigger] map[t] < out.accept.len(),
        decreases n - s,
    ))]
    while s < n {
        if live[s] {
            let t = out.create_state(work);
            map.set(s, t);
            out.set_accept(t, a.accept[s]);
        }
        s += 1;
    }
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.ok(),
            map.len() == n,
            live.len() == n,
            n == a.trans.len(),
            well_formed(a.accept@, a.trans@),
            forall|t: int| 0 <= t < n && live[t] ==> #[trigger] map[t] < out.accept.len(),
        decreases n - s,
    ))]
    while s < n {
        if live[s] {
            let ts = &a.trans[s];
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    out.ok(),
                    s < n,
                    live[s as int],
                    map.len() == n,
                    live.len() == n,
                    ts@ == a.trans[s as int]@,
                    edges(ts@, n as int),
                    forall|t: int| 0 <= t < n && live[t] ==> #[trigger] map[t] < out.accept.len(),
                decreases ts.len() - k,
            ))]
            while k < ts.len() {
                let (min, max, d) = ts[k];
                proof! {
                    assert(edge(ts@[k as int], n as int));
                }
                if live[d] {
                    out.add(map[s], map[d], min, max, work);
                }
                k += 1;
            }
        }
        s += 1;
    }
    out.finish(work)
}

/// Lucene's `mergeAcceptStatesWithNoTransition`: the accepting states with
/// no transition become one.
#[verus_verify]
fn merge_accept_states_with_no_transition(a: Automaton, work: &mut u64) -> Automaton {
    proof! {
        use_type_invariant(&a);
    }
    let n = a.len();
    let mut combined: Vec<usize> = Vec::new();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.accept.len(),
            n == a.trans.len(),
            s <= n,
            combined.len() <= s,
            ascending(combined@),
            forall|j: int| 0 <= j < combined.len() ==> j <= #[trigger] combined@[j] < s,
        decreases n - s,
    ))]
    while s < n {
        if a.accept[s] && a.trans[s].is_empty() {
            combined.push(s);
            proof! {
                assert forall|j: int, k: int| #![trigger combined@[j], combined@[k]]
                    0 <= j < k < combined.len() implies combined@[j] < combined@[k] by {
                    if k == combined.len() - 1 {
                        assert(combined@[j] < s);
                    }
                }
            };
        }
        s += 1;
    }
    if combined.len() <= 1 {
        return a;
    }
    let mut out = Builder::new();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.ok(),
            merge_set(combined@),
            n == a.accept.len(),
            s <= n,
            forall|t: int| 0 <= t < s ==> #[trigger] remap_spec(combined@, t) < out.accept.len(),
        decreases n - s,
    ))]
    while s < n {
        let r = remap(&combined, s);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                out.ok(),
                forall|t: int| 0 <= t < s ==> #[trigger] remap_spec(combined@, t) <
                    out.accept.len(),
            decreases r + 1 - out.accept.len(),
        ))]
        while out.len() <= r {
            out.create_state(work);
        }
        if a.accept[s] {
            out.set_accept(r, true);
        }
        s += 1;
    }
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.ok(),
            merge_set(combined@),
            n == a.trans.len(),
            well_formed(a.accept@, a.trans@),
            forall|t: int| 0 <= t < n ==> #[trigger] remap_spec(combined@, t) < out.accept.len(),
        decreases n - s,
    ))]
    while s < n {
        let ts = &a.trans[s];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                out.ok(),
                s < n,
                merge_set(combined@),
                ts@ == a.trans[s as int]@,
                edges(ts@, n as int),
                forall|t: int| 0 <= t < n ==> #[trigger] remap_spec(combined@, t) <
                    out.accept.len(),
            decreases ts.len() - k,
        ))]
        while k < ts.len() {
            let (min, max, d) = ts[k];
            proof! {
                assert(edge(ts@[k as int], n as int));
            }
            let from = remap(&combined, s);
            let to = remap(&combined, d);
            out.add(from, to, min, max, work);
            k += 1;
        }
        s += 1;
    }
    out.finish(work)
}

#[verus_verify]
fn is_empty_language(a: &Automaton) -> bool {
    proof! {
        use_type_invariant(a);
    }
    let from = reachable_from_initial(a);
    let n = a.len();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from.len() == n,
            n == a.accept.len(),
        decreases n - s,
    ))]
    while s < n {
        if from[s] && a.accept[s] {
            return false;
        }
        s += 1;
    }
    true
}

/// The initial state accepts and loops on every code point, alone.
#[verus_verify]
fn is_total(a: &Automaton) -> bool {
    proof! {
        use_type_invariant(a);
    }
    if a.len() == 0 || !a.accept[0] || a.trans[0].len() != 1 {
        return false;
    }
    let (min, max, d) = a.trans[0][0];
    min == MIN_CODE_POINT && max == MAX_CODE_POINT && d == 0
}

/// Lucene's `getSingleton`: the automaton accepts exactly one string.
#[verus_verify]
fn is_singleton(a: &Automaton) -> bool {
    proof! {
        use_type_invariant(a);
    }
    let n = a.len();
    if n == 0 {
        return false;
    }
    let mut visited: Vec<bool> = vec![false; n];
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            visited.len() == n,
            n == a.trans.len(),
            n == a.accept.len(),
            well_formed(a.accept@, a.trans@),
            s < n,
            !visited[s as int],
        decreases n - trues(visited@),
    ))]
    loop {
        proof! {
            lemma_trues_set(visited@, s as int);
            lemma_trues_bound(visited@.update(s as int, true));
        }
        visited.set(s, true);
        if !a.accept[s] {
            let ts = &a.trans[s];
            if ts.len() == 1 {
                let (min, max, d) = ts[0];
                proof! {
                    assert(edge(ts@[0], n as int));
                }
                if min == max && !visited[d] {
                    s = d;
                    continue;
                }
            }
        } else if a.trans[s].is_empty() {
            return true;
        }
        return false;
    }
}

/// Lucene 9's recursion limit in `isFinite`.
#[verus_verify]
const MAX_RECURSION_LEVEL: usize = 1000;

/// Lucene 9's recursive `isFinite` walks transitions depth first, in label
/// order, and throws past 1000 levels unless it finds a cycle first.
#[verus_verify]
fn finite_check_overflows(a: &Automaton) -> bool {
    proof! {
        use_type_invariant(a);
    }
    let n = a.len();
    if n == 0 {
        return false;
    }
    let mut path: Vec<bool> = vec![false; n];
    let mut visited: Vec<bool> = vec![false; n];
    // (state, next transition index); the level is the stack depth - 1.
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(1);
    stack.push((0, 0));
    path.set(0, true);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.trans.len(),
            n == a.accept.len(),
            well_formed(a.accept@, a.trans@),
            path.len() == n,
            visited.len() == n,
            walk(a, stack@, path@, visited@),
        decreases n - trues(visited@), n - trues(path@), left(a, stack@),
    ))]
    loop {
        if stack.is_empty() {
            break;
        }
        let top = stack.len() - 1;
        let (state, next) = stack[top];
        proof! {
            lemma_trues_bound(visited@);
            lemma_trues_bound(path@);
        }
        if next < a.trans[state].len() {
            let d = a.trans[state][next].2;
            proof! {
                assert(edge(a.trans[state as int]@[next as int], n as int));
            }
            stack.set(top, (state, next + 1));
            if path[d] {
                return false; // a cycle: infinite, no overflow
            }
            if !visited[d] {
                if stack.len() > MAX_RECURSION_LEVEL {
                    return true;
                }
                proof! {
                    lemma_trues_set(path@, d as int);
                }
                path.set(d, true);
                stack.push((d, 0));
                proof! {
                    lemma_trues_bound(path@);
                    let st = stack@;
                    assert forall|j: int, k: int| #![trigger st[j], st[k]] 0 <= j < k < st.len()
                        implies st[j].0 != st[k].0 by {
                        if k == st.len() - 1 {
                            assert(path[st[j].0 as int]);
                        }
                    }
                };
            }
        } else {
            proof! {
                lemma_trues_set(visited@, state as int);
            }
            path.set(state, false);
            visited.set(state, true);
            proof_decl! { let ghost before = stack@; }
            stack.pop();
            proof! {
                lemma_trues_bound(visited@);
                let st = stack@;
                assert forall|j: int| 0 <= j < st.len() implies path[(#[trigger] st[j]).0 as int]
                    by {
                    assert(before[j] == st[j]);
                    assert(st[j].0 != state);
                }
            };
        }
    }
    false
}

/// How many states `list` has together, or `None` past `MAX_STATES`.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> t == states(list@, list@.len() as int) && t <= MAX_STATES,
)]
fn total_states(list: &[Automaton]) -> Option<usize> {
    let mut total = 0usize;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= list.len(),
            total == states(list@, i as int),
            total <= MAX_STATES,
        decreases list.len() - i,
    ))]
    while i < list.len() {
        let n = list[i].len();
        if n > MAX_STATES - total {
            return None;
        }
        total += n;
        i += 1;
    }
    Some(total)
}

/// For each automaton `u` of `list`, the first one after it that a follow set
/// takes something from or ends at (the list's length when none is), with the
/// states before that one: one that accepts the empty string and has no
/// transition from its initial state (the empty string's) adds nothing and is
/// passed over, or `n` copies of it would be walked once from each accepting
/// state before them, `n * n / 2` steps that no work is counted for (#5467).
#[verus_spec(r =>
    requires
        total == states(list@, list@.len() as int),
        forall|j: int| 0 <= j < list.len() ==> (#[trigger] list@[j]).accept.len() > 0,
    ensures
        r.len() == list.len(),
        forall|u: int| 0 <= u < list.len() ==> {
            &&& u < (#[trigger] r@[u]).0 <= list.len()
            &&& r@[u].1 == states(list@, r@[u].0 as int)
        },
)]
fn follow_targets(list: &[Automaton], total: usize) -> Vec<(usize, usize)> {
    let m = list.len();
    let mut next: Vec<(usize, usize)> = vec![(m, total); m];
    // The target from `u` on, itself included, and the states before `u`.
    let mut later = (m, total);
    let mut before = total;
    let mut u = m;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == list.len(),
            next.len() == m,
            u <= later.0 <= m,
            later.1 == states(list@, later.0 as int),
            before == states(list@, u as int),
            forall|j: int| 0 <= j < m ==> (#[trigger] list@[j]).accept.len() > 0,
            forall|k: int| u <= k < m ==> {
                &&& k < (#[trigger] next@[k]).0 <= m
                &&& next@[k].1 == states(list@, next@[k].0 as int)
            },
        decreases u,
    ))]
    while u > 0 {
        u -= 1;
        next.set(u, later);
        let a: &Automaton = &list[u];
        proof! {
            use_type_invariant(a);
            lemma_states_mono(list@, 0, u as int);
            assert(a.accept.len() > 0);
        }
        before -= a.len();
        if !(a.accept[0] && a.trans[0].is_empty()) {
            later = (u, before);
        }
    }
    next
}

/// Lucene's `concatenate` on `result`, which holds `list`'s states one
/// after another: each automaton's transitions, and from each accepting
/// state those of the next automata's initial states, through every one
/// that accepts the empty string. False as soon as the work is over budget: one
/// automaton can have an accepting state for each of its states (#4869).
#[expect(
    clippy::too_many_lines,
    reason = "Lucene's `concatenate` loops, each with the invariants that keep its offsets in range"
)]
#[verus_spec(ok =>
    requires
        old(result).ok(),
        old(result).accept.len() == states(list@, list@.len() as int),
        forall|j: int| 0 <= j < list.len() ==> (#[trigger] list@[j]).accept.len() > 0,
    ensures
        final(result).ok(),
        final(result).accept.len() == old(result).accept.len(),
)]
fn link(list: &[Automaton], result: &mut Builder, work: &mut u64) -> bool {
    let m = list.len();
    proof_decl! { let ghost total = result.accept.len(); }
    let next = follow_targets(list, result.len());
    let mut offset: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            result.ok(),
            result.accept.len() == total,
            total == old(result).accept.len(),
            total == states(list@, m as int),
            total == old(result).accept.len(),
            m == list.len(),
            i <= m,
            next.len() == m,
            forall|u: int| 0 <= u < m ==> {
                &&& u < (#[trigger] next@[u]).0 <= m
                &&& next@[u].1 == states(list@, next@[u].0 as int)
            },
            offset == states(list@, i as int),
            forall|j: int| 0 <= j < m ==> (#[trigger] list@[j]).accept.len() > 0,
        decreases m - i,
    ))]
    while i < m {
        if over_budget(*work) {
            return false;
        }
        let a: &Automaton = &list[i];
        proof! {
            use_type_invariant(a);
            lemma_states_mono(list@, i + 1, m as int);
        }
        let n = a.len();
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                result.ok(),
                result.accept.len() == total,
                total == states(list@, m as int),
                total == old(result).accept.len(),
                m == list.len(),
                i < m,
                next.len() == m,
                forall|u: int| 0 <= u < m ==> {
                    &&& u < (#[trigger] next@[u]).0 <= m
                    &&& next@[u].1 == states(list@, next@[u].0 as int)
                },
                *a == list@[i as int],
                n == a.accept.len(),
                n == a.trans.len(),
                well_formed(a.accept@, a.trans@),
                offset + n == states(list@, i + 1),
                states(list@, i + 1) <= total,
                forall|j: int| 0 <= j < m ==> (#[trigger] list@[j]).accept.len() > 0,
            decreases n - s,
        ))]
        while s < n {
            if over_budget(*work) {
                return false;
            }
            let ts = &a.trans[s];
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    result.ok(),
                    result.accept.len() == total,
                    s < n,
                    ts@ == a.trans[s as int]@,
                    edges(ts@, n as int),
                    offset + n <= total,
                decreases ts.len() - k,
            ))]
            while k < ts.len() {
                let (min, max, d) = ts[k];
                proof! {
                    assert(edge(ts@[k as int], n as int));
                }
                result.add(offset + s, offset + d, min, max, work);
                k += 1;
            }
            if a.accept[s] {
                let (mut upto, mut at) = next[i];
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        result.ok(),
                        result.accept.len() == total,
                        total == states(list@, m as int),
                        total == old(result).accept.len(),
                        m == list.len(),
                        i < upto <= m,
                        next.len() == m,
                        forall|u: int| 0 <= u < m ==> {
                            &&& u < (#[trigger] next@[u]).0 <= m
                            &&& next@[u].1 == states(list@, next@[u].0 as int)
                        },
                        s < n,
                        offset + n <= total,
                        at == states(list@, upto as int),
                        forall|j: int| 0 <= j < m ==> (#[trigger] list@[j]).accept.len() > 0,
                    decreases m - upto,
                ))]
                loop {
                    if upto >= m {
                        result.set_accept(offset + s, true);
                        break;
                    }
                    if over_budget(*work) {
                        return false;
                    }
                    let f: &Automaton = &list[upto];
                    proof! {
                        use_type_invariant(f);
                        lemma_states_mono(list@, upto + 1, m as int);
                        assert(f.accept.len() > 0);
                    }
                    let fs = &f.trans[0];
                    let mut k = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            result.ok(),
                            result.accept.len() == total,
                            s < n,
                            offset + n <= total,
                            fs@ == f.trans[0]@,
                            edges(fs@, f.accept.len() as int),
                            at + f.accept.len() <= total,
                        decreases fs.len() - k,
                    ))]
                    while k < fs.len() {
                        let (min, max, d) = fs[k];
                        proof! {
                            assert(edge(fs@[k as int], f.accept.len() as int));
                        }
                        result.add(offset + s, at + d, min, max, work);
                        k += 1;
                    }
                    if f.accept[0] {
                        let later = next[upto];
                        upto = later.0;
                        at = later.1;
                    } else {
                        break;
                    }
                }
            }
            s += 1;
        }
        offset += n;
        i += 1;
    }
    true
}

/// Lucene 10's `concatenate`.
#[verus_verify]
fn concatenate(list: &[Automaton], work: &mut u64) -> Built {
    let m = list.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == list.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] list@[j]).accept.len() > 0,
        decreases m - i,
    ))]
    while i < m {
        if list[i].len() == 0 {
            return Ok(make_empty());
        }
        i += 1;
    }
    let Some(total) = total_states(list) else {
        return Err(Build::Unknown);
    };
    let mut result = Builder::new();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            result.ok(),
            result.accept.len() == s,
            s <= total,
        decreases total - s,
    ))]
    while s < total {
        result.create_state(work);
        s += 1;
    }
    if !link(list, &mut result, work) {
        return Err(Build::Unknown);
    }
    if result.len() == 0 {
        result.create_state(work);
    }
    let a = finish_in_budget(result, work)?;
    remove_dead_in_budget(a, work)
}

/// Lucene 9's `concatenate`: an empty operand ends it with the states made
/// so far, and dead states stay.
#[verus_verify]
fn concatenate_9(list: &[Automaton], work: &mut u64) -> Built {
    if total_states(list).is_none() {
        return Err(Build::Unknown);
    }
    let m = list.len();
    let mut result = Builder::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            result.ok(),
            m == list.len(),
            i <= m,
            result.accept.len() == states(list@, i as int),
            forall|j: int| 0 <= j < i ==> (#[trigger] list@[j]).accept.len() > 0,
        decreases m - i,
    ))]
    while i < m {
        let n = list[i].len();
        if n == 0 {
            return Ok(result.finish(work));
        }
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                result.ok(),
                result.accept.len() == states(list@, i as int) + s,
                s <= n,
            decreases n - s,
        ))]
        while s < n {
            result.create_state(work);
            s += 1;
        }
        i += 1;
    }
    if !link(list, &mut result, work) {
        return Err(Build::Unknown);
    }
    if result.len() == 0 {
        result.create_state(work);
    }
    finish_in_budget(result, work)
}

/// Lucene's `union` before it is finished: a new initial state with each
/// operand's initial transitions.
#[verus_spec(r => ensures r.ok())]
fn union_nfa(list: &[Automaton], work: &mut u64) -> Builder {
    let mut result = Builder::new();
    result.create_state(work);
    let m = list.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            result.ok(),
            m == list.len(),
            i <= m,
            result.accept.len() == 1 + states(list@, i as int),
        decreases m - i,
    ))]
    while i < m {
        result.copy_from(&list[i], work);
        i += 1;
    }
    let mut offset: usize = 1;
    let mut i = 0;
    proof! {
        lemma_states_mono(list@, 0, m as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            result.ok(),
            m == list.len(),
            i <= m,
            result.accept.len() == 1 + states(list@, m as int),
            states(list@, m as int) >= 0,
            offset == 1 + states(list@, i as int),
        decreases m - i,
    ))]
    while i < m {
        let n = list[i].len();
        if n != 0 {
            result.add_epsilon(0, offset, work);
            proof! {
                lemma_states_mono(list@, i + 1, m as int);
            }
            offset += n;
        }
        i += 1;
    }
    result
}

/// Lucene 10's `union`.
#[verus_verify]
fn union(list: &[Automaton], work: &mut u64) -> Built {
    let result = union_nfa(list, work).guard(*work)?.finish(work);
    Ok(merge_accept_states_with_no_transition(
        remove_dead_states(result, work),
        work,
    ))
}

/// Lucene 9's `union`.
#[verus_verify]
fn union_9(list: &[Automaton], work: &mut u64) -> Built {
    let result = union_nfa(list, work).guard(*work)?.finish(work);
    Ok(remove_dead_states(result, work))
}

/// Some transition of `a` goes to its initial state.
#[verus_spec(r =>
    ensures
        r == exists|s: int, k: int|
            0 <= s < a.trans@.len() && 0 <= k < a.trans@[s]@.len() && #[trigger] a.trans@[s]@[k].2
                == 0,
)]
fn to_initial(a: &Automaton) -> bool {
    let n = a.trans.len();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.trans@.len(),
            s <= n,
            forall|s2: int, k: int|
                0 <= s2 < s && 0 <= k < a.trans@[s2]@.len() ==> #[trigger] a.trans@[s2]@[k].2 != 0,
        decreases n - s,
    ))]
    while s < n {
        let ts = &a.trans[s];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == a.trans@.len(),
                s < n,
                *ts == a.trans@[s as int],
                k <= ts@.len(),
                forall|s2: int, k2: int|
                    0 <= s2 < s && 0 <= k2 < a.trans@[s2]@.len() ==> #[trigger] a.trans@[s2]@[k2].2
                        != 0,
                forall|k2: int| 0 <= k2 < k ==> #[trigger] ts@[k2].2 != 0,
            decreases ts.len() - k,
        ))]
        while k < ts.len() {
            if ts[k].2 == 0 {
                return true;
            }
            k += 1;
        }
        s += 1;
    }
    false
}

/// Lucene 10's `optional`.
#[verus_verify]
fn optional(a: Automaton, work: &mut u64) -> Automaton {
    proof! {
        use_type_invariant(&a);
    }
    if a.len() > 0 && a.accept[0] {
        return a;
    }
    if !to_initial(&a) {
        let mut result = a;
        if result.len() == 0 {
            result = result.with_state(work);
        }
        proof! {
            use_type_invariant(&result);
        }
        return result.with_accept(0, true);
    }
    let mut result = Builder::new();
    result.create_state(work);
    result.set_accept(0, true);
    result.copy_from(&a, work);
    result.add_epsilon(0, 1, work);
    result.finish(work)
}

/// Lucene 9's `optional`.
#[verus_verify]
fn optional_9(a: Automaton, work: &mut u64) -> Automaton {
    let mut result = Builder::new();
    result.create_state(work);
    result.set_accept(0, true);
    if a.len() > 0 {
        result.copy_from(&a, work);
        result.add_epsilon(0, 1, work);
    }
    result.finish(work)
}

/// How many states accept.
#[verus_verify]
fn accepting(a: &Automaton) -> usize {
    let n = a.accept.len();
    let mut count = 0usize;
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.accept.len(),
            count <= s,
            s <= n,
        decreases n - s,
    ))]
    while s < n {
        if a.accept[s] {
            count += 1;
        }
        s += 1;
    }
    count
}

/// Lucene 10's `repeat` (`*`).
#[verus_verify]
#[expect(
    clippy::too_many_lines,
    reason = "Lucene's `repeat` loops, each with the invariants that keep its state map in range"
)]
fn repeat_star(a: Automaton, work: &mut u64) -> Automaton {
    proof! {
        use_type_invariant(&a);
    }
    let n = a.len();
    if n == 0 {
        return a;
    }
    if a.accept[0] && accepting(&a) == 1 {
        return a;
    }
    let mut b = Builder::new();
    b.create_state(work);
    b.set_accept(0, true);
    let mut map: Vec<usize> = vec![0usize; n];
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            b.accept.len() >= 1,
            map.len() == n,
            n == a.accept.len(),
            n == a.trans.len(),
            forall|t: int| 0 <= t < n ==> #[trigger] map[t] < b.accept.len(),
        decreases n - s,
    ))]
    while s < n {
        if !a.accept[s] {
            let t = b.create_state(work);
            map.set(s, t);
        } else if a.trans[s].is_empty() {
            map.set(s, 0);
        } else {
            let t = b.create_state(work);
            map.set(s, t);
            b.set_accept(t, true);
        }
        s += 1;
    }
    proof_decl! { let ghost size = b.accept.len(); }
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            b.accept.len() == size,
            map.len() == n,
            n == a.trans.len(),
            well_formed(a.accept@, a.trans@),
            forall|t: int| 0 <= t < n ==> #[trigger] map[t] < size,
        decreases n - s,
    ))]
    while s < n {
        let ts = &a.trans[s];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                b.ok(),
                b.accept.len() == size,
                s < n,
                map.len() == n,
                ts@ == a.trans[s as int]@,
                edges(ts@, n as int),
                forall|t: int| 0 <= t < n ==> #[trigger] map[t] < size,
            decreases ts.len() - k,
        ))]
        while k < ts.len() {
            let (min, max, d) = ts[k];
            proof! {
                assert(edge(ts@[k as int], n as int));
            }
            b.add(map[s], map[d], min, max, work);
            k += 1;
        }
        s += 1;
    }
    let first = &a.trans[0];
    proof! {
        assert(edges(first@, n as int));
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            b.accept.len() == size,
            size >= 1,
            map.len() == n,
            edges(first@, n as int),
            forall|t: int| 0 <= t < n ==> #[trigger] map[t] < size,
        decreases first.len() - k,
    ))]
    while k < first.len() {
        let (min, max, d) = first[k];
        proof! {
            assert(edge(first@[k as int], n as int));
        }
        b.add(0, map[d], min, max, work);
        k += 1;
    }
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            b.accept.len() == size,
            map.len() == n,
            n == a.accept.len(),
            edges(first@, n as int),
            forall|t: int| 0 <= t < n ==> #[trigger] map[t] < size,
        decreases n - s,
    ))]
    while s < n && !over_budget(*work) {
        if a.accept[s] && map[s] != 0 {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    b.ok(),
                    b.accept.len() == size,
                    s < n,
                    map.len() == n,
                    edges(first@, n as int),
                    forall|t: int| 0 <= t < n ==> #[trigger] map[t] < size,
                decreases first.len() - k,
            ))]
            while k < first.len() {
                let (min, max, d) = first[k];
                proof! {
                    assert(edge(first@[k as int], n as int));
                }
                b.add(map[s], map[d], min, max, work);
                k += 1;
            }
        }
        s += 1;
    }
    remove_dead_states(b.finish(work), work)
}

/// Lucene 9's `repeat` (`*`). As [`repeat_star`], cut short over budget.
#[verus_verify]
fn repeat_star_9(a: Automaton, work: &mut u64) -> Automaton {
    proof! {
        use_type_invariant(&a);
    }
    let n = a.len();
    if n == 0 {
        return a;
    }
    let mut b = Builder::new();
    b.create_state(work);
    b.set_accept(0, true);
    b.copy_from(&a, work);
    let first = &a.trans[0];
    proof! {
        assert(edges(first@, n as int));
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            b.accept.len() == n + 1,
            edges(first@, n as int),
        decreases first.len() - k,
    ))]
    while k < first.len() {
        let (min, max, d) = first[k];
        proof! {
            assert(edge(first@[k as int], n as int));
        }
        b.add(0, d + 1, min, max, work);
        k += 1;
    }
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b.ok(),
            b.accept.len() == n + 1,
            n == a.accept.len(),
            edges(first@, n as int),
        decreases n - s,
    ))]
    while s < n && !over_budget(*work) {
        if a.accept[s] {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    b.ok(),
                    b.accept.len() == n + 1,
                    s < n,
                    edges(first@, n as int),
                decreases first.len() - k,
            ))]
            while k < first.len() {
                let (min, max, d) = first[k];
                proof! {
                    assert(edge(first@[k as int], n as int));
                }
                b.add(s + 1, d + 1, min, max, work);
                k += 1;
            }
        }
        s += 1;
    }
    b.finish(work)
}

/// `count` copies of `a`, the allocations `vec![a.clone(); count]` makes.
#[verus_spec(r =>
    ensures
        r.len() == count,
        forall|j: int| 0 <= j < count ==> (#[trigger] r@[j]).accept@ == a.accept@,
)]
fn copies(a: &Automaton, count: usize) -> Vec<Automaton> {
    let mut list: Vec<Automaton> = Vec::with_capacity(count);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            list.len() == i,
            i <= count,
            forall|j: int| 0 <= j < i ==> (#[trigger] list@[j]).accept@ == a.accept@,
        decreases count - i,
    ))]
    while i < count {
        list.push(a.copy());
        i += 1;
    }
    list
}

/// `a`'s states (at least one) times `count`, saturating.
#[verus_verify]
fn repeat_size(a: &Automaton, count: u32) -> usize {
    let n = a.len();
    let size = core::cmp::max(n, 1);
    (count as usize).saturating_mul(size)
}

/// Lucene 10's `repeat(a, count)` (`{count,}`).
#[verus_verify]
fn repeat_min(a: Automaton, count: u32, work: &mut u64) -> Built {
    if count == 0 {
        return Ok(repeat_star(a, work));
    }
    if repeat_size(&a, count) > MAX_STATES {
        return Err(Build::Unknown);
    }
    let mut list = copies(&a, count as usize);
    list.push(repeat_star(a, work));
    concatenate(&list, work)
}

/// Lucene 9's `repeat(a, count)` (`{count,}`).
#[verus_verify]
fn repeat_min_9(a: Automaton, count: u32, work: &mut u64) -> Built {
    if count == 0 {
        return Ok(repeat_star_9(a, work));
    }
    if repeat_size(&a, count) > MAX_STATES {
        return Err(Build::Unknown);
    }
    let mut list = copies(&a, count as usize);
    list.push(repeat_star_9(a, work));
    concatenate_9(&list, work)
}

/// Lucene's `repeat(a, min, max)` after its first `min` copies `b`: each of
/// the `max - min` more copies of `a` follows the accepting states before
/// it. It stops once the work is over budget, where its callers have no use for
/// the rest: each copy can cost as much as the budget (#4869).
#[verus_spec(r => ensures r.ok())]
fn repeat_tail(a: &Automaton, b: &Automaton, min: u32, max: u32, work: &mut u64) -> Builder {
    proof! {
        use_type_invariant(a);
        use_type_invariant(b);
    }
    let mut prev_accept: Vec<usize> = Vec::new();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            forall|j: int| 0 <= j < prev_accept.len() ==> #[trigger] prev_accept@[j] <
                b.accept.len(),
        decreases b.accept.len() - s,
    ))]
    while s < b.accept.len() {
        if b.accept[s] {
            prev_accept.push(s);
        }
        s += 1;
    }
    let mut builder = Builder::new();
    builder.copy_from(b, work);
    let mut i = min;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            builder.ok(),
            forall|j: int| 0 <= j < prev_accept.len() ==> #[trigger] prev_accept@[j] <
                builder.accept.len(),
        decreases max - i,
    ))]
    while i < max && !over_budget(*work) {
        let n = builder.len();
        builder.copy_from(a, work);
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                builder.ok(),
                builder.accept.len() == n + a.accept.len(),
                forall|j: int| 0 <= j < prev_accept.len() ==> #[trigger] prev_accept@[j] < n,
            decreases prev_accept.len() - j,
        ))]
        while j < prev_accept.len() && !over_budget(*work) {
            builder.add_epsilon(prev_accept[j], n, work);
            j += 1;
        }
        prev_accept = Vec::new();
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                builder.accept.len() == n + a.accept.len(),
                forall|j: int| 0 <= j < prev_accept.len() ==> #[trigger] prev_accept@[j] <
                    builder.accept.len(),
            decreases a.accept.len() - s,
        ))]
        while s < a.accept.len() {
            if a.accept[s] {
                prev_accept.push(s + n);
            }
            s += 1;
        }
        i += 1;
    }
    builder
}

/// Lucene 10's `repeat(a, min, max)` (`{min,max}`).
#[verus_verify]
fn repeat_min_max(a: Automaton, min: u32, max: u32, work: &mut u64) -> Built {
    if min > max {
        return Ok(make_empty());
    }
    if repeat_size(&a, max) > MAX_STATES {
        return Err(Build::Unknown);
    }
    let b = if min == 0 {
        make_empty_string(work)
    } else if min == 1 {
        a.copy()
    } else {
        concatenate(&copies(&a, min as usize), work)?
    };
    let builder = repeat_tail(&a, &b, min, max, work);
    // The budget alone: `guard` holds the size to `MAX_STATES` once the dead
    // states are gone.
    if over_budget(*work) {
        return Err(Build::Unknown);
    }
    let a = finish_in_budget(builder, work)?;
    remove_dead_in_budget(a, work)
}

/// Lucene 9's `repeat(a, min, max)` (`{min,max}`).
#[verus_verify]
fn repeat_min_max_9(a: Automaton, min: u32, max: u32, work: &mut u64) -> Built {
    if min > max {
        return Ok(make_empty());
    }
    if repeat_size(&a, max) > MAX_STATES {
        return Err(Build::Unknown);
    }
    let b = if min == 0 {
        make_empty_string(work)
    } else if min == 1 {
        a.copy()
    } else {
        concatenate_9(&copies(&a, min as usize), work)?
    };
    let builder = repeat_tail(&a, &b, min, max, work);
    if over_budget(*work) {
        return Err(Build::Unknown);
    }
    finish_in_budget(builder, work)
}

/// Lucene's `totalize`: a dead state that loops on every code point, and a
/// transition to it on each code point a state has none for. Each state's
/// transitions then `tiles` the code points (#2648).
#[expect(
    clippy::too_many_lines,
    reason = "the tiling invariant of each state's loop, as `totalize`'s proof needs it"
)]
#[verus_spec(r =>
    requires
        a.is_det(),
    ensures
        r.is_det(),
        r.is_total(),
        r.accept.len() == a.accept.len() + 1,
)]
fn totalize(a: &Automaton, work: &mut u64) -> Automaton {
    proof! {
        use_type_invariant(a);
    }
    let n = a.len();
    let mut result = Builder::new();
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            result.ok(),
            result.accept.len() == s,
            s <= n,
            n == a.accept.len(),
            forall|t: int| 0 <= t < s ==> (#[trigger] result.trans[t]@).len() == 0,
        decreases n - s,
    ))]
    while s < n {
        let t = result.create_state(work);
        result.set_accept(t, a.accept[s]);
        s += 1;
    }
    let dead = result.create_state(work);
    result.add(dead, dead, MIN_CODE_POINT, MAX_CODE_POINT, work);
    proof! {
        assert(result.trans[dead as int]@ == seq![(MIN_CODE_POINT, MAX_CODE_POINT, dead)]);
    }
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            result.ok(),
            result.accept.len() == n + 1,
            dead == n,
            n == a.trans.len(),
            well_formed(a.accept@, a.trans@),
            a.is_det(),
            s <= n,
            forall|t: int| 0 <= t < s ==> tiles(#[trigger] result.trans[t]@),
            forall|t: int| s <= t < n ==> (#[trigger] result.trans[t]@).len() == 0,
            result.trans[dead as int]@ == seq![(MIN_CODE_POINT, MAX_CODE_POINT, dead)],
        decreases n - s,
    ))]
    while s < n {
        let ts = &a.trans[s];
        proof! {
            assert(edges(ts@, n as int));
            assert(deterministic(ts@));
        }
        proof_decl! { let ghost before = result.trans@; }
        let mut maxi = MIN_CODE_POINT;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                result.ok(),
                result.accept.len() == n + 1,
                result.trans.len() == before.len(),
                dead == n,
                s < n,
                ts@ == a.trans[s as int]@,
                edges(ts@, n as int),
                deterministic(ts@),
                k <= ts.len(),
                k == 0 ==> maxi == MIN_CODE_POINT,
                k > 0 ==> maxi == ts@[k - 1].1 + 1,
                tiles_to(result.trans[s as int]@, maxi as int),
                forall|t: int| 0 <= t < before.len() && t != s ==> #[trigger] result.trans[t]@ ==
                    before[t]@,
            decreases ts.len() - k,
        ))]
        while k < ts.len() {
            let (min, max, d) = ts[k];
            proof! {
                assert(edge(ts@[k as int], n as int));
                if k > 0 {
                    assert(ts@[k - 1].1 < ts@[k as int].0);
                }
            }
            proof_decl! { let ghost mid = result.trans@; }
            if min > maxi {
                result.add(s, dead, maxi, min - 1, work);
            }
            proof! {
                assert forall|t: int| 0 <= t < before.len() && t != s implies
                    #[trigger] result.trans[t]@
                    == before[t]@ by {
                    assert(result.trans[t]@ == mid[t]@);
                }
            }
            proof_decl! { let ghost mid = result.trans@; }
            result.add(s, d, min, max, work);
            proof! {
                assert forall|t: int| 0 <= t < before.len() && t != s implies
                    #[trigger] result.trans[t]@
                    == before[t]@ by {
                    assert(result.trans[t]@ == mid[t]@);
                }
            }
            if max + 1 > maxi {
                maxi = max + 1;
            }
            k += 1;
        }
        proof_decl! { let ghost mid = result.trans@; }
        if maxi <= MAX_CODE_POINT {
            result.add(s, dead, maxi, MAX_CODE_POINT, work);
        }
        proof! {
            assert(tiles(result.trans[s as int]@));
            assert forall|t: int| 0 <= t < s + 1 implies tiles(#[trigger] result.trans[t]@) by {
                if t < s {
                    assert(result.trans[t]@ == mid[t]@);
                    assert(mid[t]@ == before[t]@);
                }
            }
            assert forall|t: int| s + 1 <= t < n implies (#[trigger] result.trans[t]@).len() == 0
                by {
                assert(result.trans[t]@ == mid[t]@);
                assert(mid[t]@ == before[t]@);
            }
            assert(result.trans[dead as int]@ == mid[dead as int]@);
            assert(mid[dead as int]@ == before[dead as int]@);
        }
        s += 1;
    }
    proof! {
        assert forall|t: int| 0 <= t < n + 1 implies tiles(#[trigger] result.trans[t]@) by {
            if t == n {
                assert(result.trans[dead as int]@ == seq![(MIN_CODE_POINT, MAX_CODE_POINT, dead)]);
            }
        }
        assert forall|t: int| 0 <= t < n + 1 implies raw_det(
            #[trigger] result.trans[t]@,
            (n + 1) as int,
        ) by {
            lemma_tiles_det(result.trans[t]@);
        }
    }
    result.finish_det(work)
}

/// Why `determinize` stopped: Lucene's refusal, or the work budget.
#[verus_verify]
enum Determinize {
    TooComplex,
    OverBudget,
}

/// Lucene's `complement`: determinized, totalized, acceptance negated.
#[verus_verify]
fn complement(a: Automaton, limit: u64, work: &mut u64) -> Built {
    let det = match determinize(a, limit, work) {
        Ok(det) => det,
        Err(Determinize::TooComplex) => return Err(Build::TooComplex),
        Err(Determinize::OverBudget) => return Err(Build::Unknown),
    };
    let t = totalize(&det, work).negated();
    Ok(remove_dead_states(t, work))
}

/// Lucene's `intersection`: the product automaton of the reachable pairs.
#[verus_verify]
#[expect(
    clippy::too_many_lines,
    reason = "the product construction's loops, with the invariants on its pairs"
)]
fn intersection(a1: &Automaton, a2: &Automaton, work: &mut u64) -> Built {
    proof! {
        use_type_invariant(a1);
        use_type_invariant(a2);
    }
    let n1 = a1.len();
    let n2 = a2.len();
    if n1 == 0 || n2 == 0 {
        return Ok(make_empty());
    }
    let mut c = Builder::new();
    c.create_state(work);
    let mut ids: Table<(usize, usize), usize> = Table::new();
    ids.insert((0, 0), 0);
    let mut queue: std::collections::VecDeque<(usize, usize, usize)> =
        std::collections::VecDeque::new();
    queue.push_back((0, 0, 0));
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c.ok(),
            1 <= c.accept.len() <= MAX_STATES + 1,
            n1 == a1.accept.len(),
            n1 == a1.trans.len(),
            n2 == a2.accept.len(),
            n2 == a2.trans.len(),
            well_formed(a1.accept@, a1.trans@),
            well_formed(a2.accept@, a2.trans@),
            forall|j: int| 0 <= j < queue@.len() ==> pair_ok(
                #[trigger] queue@[j],
                n1 as int,
                n2 as int,
                c.accept.len() as int,
            ),
            forall|k: (usize, usize)| #[trigger] ids@.contains_key(k) ==> ids@[k] < c.accept.len(),
        decreases (MAX_STATES + 2 - c.accept.len()) + queue@.len(),
    ))]
    while let Some((s1, s2, s)) = queue.pop_front() {
        // The product can stay under `MAX_STATES` and still cost many times
        // the budget in transitions: stop as soon as the work is over it,
        // not after the whole product (#3565).
        if over_budget(*work) {
            return Err(Build::Unknown);
        }
        c.set_accept(s, a1.accept[s1] && a2.accept[s2]);
        let t1 = &a1.trans[s1];
        let t2 = &a2.trans[s2];
        proof! {
            assert(edges(t1@, n1 as int));
            assert(edges(t2@, n2 as int));
        }
        proof_decl! { let ghost q0 = queue@.len(); }
        proof_decl! { let ghost c0 = c.accept.len(); }
        let mut b2 = 0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c.ok(),
                1 <= c.accept.len() <= MAX_STATES + 1,
                c.accept.len() >= c0,
                queue@.len() - q0 == c.accept.len() - c0,
                (s as int) < c.accept.len(),
                edges(t1@, n1 as int),
                edges(t2@, n2 as int),
                b2 <= t2.len(),
                forall|j: int| 0 <= j < queue@.len() ==> pair_ok(
                    #[trigger] queue@[j],
                    n1 as int,
                    n2 as int,
                    c.accept.len() as int,
                ),
                forall|k: (usize, usize)| #[trigger] ids@.contains_key(k) ==> ids@[k] <
                    c.accept.len(),
            decreases t1.len() - k,
        ))]
        while k < t1.len() {
            let (min1, max1, d1) = t1[k];
            proof! {
                assert(edge(t1@[k as int], n1 as int));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    b2 <= t2.len(),
                decreases t2.len() - b2,
            ))]
            while b2 < t2.len() && t2[b2].1 < min1 {
                b2 += 1;
            }
            let mut n = b2;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    c.ok(),
                    1 <= c.accept.len() <= MAX_STATES + 1,
                    c.accept.len() >= c0,
                    queue@.len() - q0 == c.accept.len() - c0,
                    (s as int) < c.accept.len(),
                    edges(t2@, n2 as int),
                    (d1 as int) < n1,
                    min1 <= max1 <= MAX_CODE_POINT,
                    n <= t2.len(),
                    forall|j: int| 0 <= j < queue@.len() ==> pair_ok(
                        #[trigger] queue@[j],
                        n1 as int,
                        n2 as int,
                        c.accept.len() as int,
                    ),
                    forall|k: (usize, usize)| #[trigger] ids@.contains_key(k) ==> ids@[k]
                        < c.accept.len(),
                decreases t2.len() - n,
            ))]
            while n < t2.len() && max1 >= t2[n].0 {
                let (min2, max2, d2) = t2[n];
                proof! {
                    assert(edge(t2@[n as int], n2 as int));
                }
                if max2 >= min1 {
                    let r = match ids.get(&(d1, d2)) {
                        Some(r) => r,
                        None => {
                            let r = c.create_state(work);
                            if r > MAX_STATES {
                                return Err(Build::Unknown);
                            }
                            ids.insert((d1, d2), r);
                            queue.push_back((d1, d2, r));
                            r
                        }
                    };
                    let lo = std::cmp::max(min1, min2);
                    let hi = std::cmp::min(max1, max2);
                    c.add(s, r, lo, hi, work);
                }
                n += 1;
            }
            k += 1;
        }
    }
    // `finish` counts every transition again: when that puts the work over
    // the budget, `guard` gives no verdict anyway, so stop here, before
    // sorting them and removing dead states (#3565). The caller reads "over
    // budget" from the work, not the error: put it just past the budget.
    let a = finish_in_budget(c, work)?;
    remove_dead_in_budget(a, work)
}

/// The end points of the transitions of `set`'s states, in any order.
#[verus_spec(
    requires
        below_n(set@, a.accept.len() as int),
    ensures
        points_ok(final(points)@, a.accept.len() as int),
)]
fn end_points(a: &Automaton, set: &[usize], points: &mut Vec<Point>) {
    proof! {
        use_type_invariant(a);
    }
    proof_decl! { let ghost n = a.accept.len(); }
    points.clear();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.accept.len(),
            n == a.trans.len(),
            well_formed(a.accept@, a.trans@),
            below_n(set@, n as int),
            points_ok(points@, n as int),
        decreases set.len() - j,
    ))]
    while j < set.len() {
        let s = set[j];
        let ts = &a.trans[s];
        proof! {
            assert(edges(ts@, n as int));
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                edges(ts@, n as int),
                points_ok(points@, n as int),
            decreases ts.len() - k,
        ))]
        while k < ts.len() {
            let (min, max, d) = ts[k];
            proof! {
                assert(edge(ts@[k as int], n as int));
            }
            points.push((u64::from(min), d, 1));
            points.push((u64::from(max) + 1, d, -1));
            k += 1;
        }
        j += 1;
    }
}

/// No destination open: `counts` zero again, `open` empty.
#[verus_spec(
    requires
        below_n(old(open)@, old(counts).len() as int),
    ensures
        final(counts).len() == old(counts).len(),
        final(open)@.len() == 0,
)]
fn reset(counts: &mut Vec<u32>, open: &mut Vec<usize>) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            counts.len() == old(counts).len(),
            below_n(open@, counts.len() as int),
        ensures
            open@.len() == 0,
        decreases open@.len(),
    ))]
    while let Some(d) = open.pop() {
        counts.set(d, 0);
    }
}

/// `d` in the strictly increasing `open`, where it goes.
#[verus_spec(
    requires
        ascending(old(open)@),
    ensures
        ascending(final(open)@),
        forall|x: usize| #[trigger] final(open)@.contains(x) ==> x == d || old(open)@.contains(x),
)]
fn open_insert(open: &mut Vec<usize>, d: usize) {
    if let Err(i) = search(open, d) {
        proof_decl! { let ghost before = open@; }
        open.insert(i, d);
        proof! {
            let v = open@;
            assert forall|j: int, k: int| #![trigger v[j], v[k]] 0 <= j < k < v.len() implies v[j]
                < v[k] by {
                if k < i {
                    assert(v[j] == before[j] && v[k] == before[k]);
                } else if k == i {
                    assert(v[j] == before[j]);
                } else if j < i {
                    assert(v[j] == before[j] && v[k] == before[k - 1]);
                } else if j == i {
                    assert(v[k] == before[k - 1]);
                } else {
                    assert(v[j] == before[j - 1] && v[k] == before[k - 1]);
                }
            }
            assert forall|x: usize| #[trigger] v.contains(x) implies x == d || before.contains(x)
                by {
                let j = choose|j: int| 0 <= j < v.len() && v[j] == x;
                if j < i {
                    assert(before[j] == x);
                } else if j > i {
                    assert(before[j - 1] == x);
                }
            }
        };
    }
}

/// `open` without `d`.
#[verus_spec(
    requires
        ascending(old(open)@),
    ensures
        ascending(final(open)@),
        forall|x: usize| #[trigger] final(open)@.contains(x) ==> old(open)@.contains(x),
)]
fn open_remove(open: &mut Vec<usize>, d: usize) {
    if let Ok(i) = search(open, d) {
        proof_decl! { let ghost before = open@; }
        open.remove(i);
        proof! {
            let v = open@;
            assert forall|j: int, k: int| #![trigger v[j], v[k]] 0 <= j < k < v.len() implies v[j]
                < v[k] by {
                if k < i {
                    assert(v[j] == before[j] && v[k] == before[k]);
                } else if j < i {
                    assert(v[j] == before[j] && v[k] == before[k + 1]);
                } else {
                    assert(v[j] == before[j + 1] && v[k] == before[k + 1]);
                }
            }
            assert forall|x: usize| #[trigger] v.contains(x) implies before.contains(x) by {
                let j = choose|j: int| 0 <= j < v.len() && v[j] == x;
                if j < i {
                    assert(before[j] == x);
                } else {
                    assert(before[j + 1] == x);
                }
            }
        };
    }
}

/// The points at `points[i]`'s code point, applied: each destination's
/// count of open intervals, and `open` the destinations open after it, in
/// order. The index of the next code point's first point.
#[verus_spec(j =>
    requires
        i < points.len(),
        points_ok(points@, old(counts).len() as int),
        ascending(old(open)@),
        below_n(old(open)@, old(counts).len() as int),
    ensures
        i < j <= points.len(),
        forall|k: int| i <= k < j ==> (#[trigger] points@[k]).0 == points@[i as int].0,
        j < points.len() ==> points@[j as int].0 != points@[i as int].0,
        final(counts).len() == old(counts).len(),
        ascending(final(open)@),
        below_n(final(open)@, final(counts).len() as int),
)]
fn apply(points: &[Point], i: usize, counts: &mut Vec<u32>, open: &mut Vec<usize>) -> usize {
    let point = points[i].0;
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= points.len(),
            points@[i as int].0 == point,
            forall|k: int| i <= k < j ==> (#[trigger] points@[k]).0 == point,
            counts.len() == old(counts).len(),
            points_ok(points@, counts.len() as int),
            ascending(open@),
            below_n(open@, counts.len() as int),
        decreases points.len() - j,
    ))]
    while j < points.len() && points[j].0 == point {
        let (_, d, delta) = points[j];
        proof! {
            assert(point_ok(points@[j as int], counts.len() as int));
        }
        let c = counts[d];
        proof_decl! { let ghost before = open@; }
        if delta > 0 {
            counts.set(d, c.saturating_add(1));
            if c == 0 {
                open_insert(open, d);
            }
        } else if c > 0 {
            counts.set(d, c - 1);
            if c == 1 {
                open_remove(open, d);
            }
        }
        proof! {
            assert forall|k: int| 0 <= k < open@.len() implies (#[trigger] open@[k] as int)
                < counts.len() by {
                assert(open@.contains(open@[k]));
                if open@[k] != d {
                    let l = choose|l: int| 0 <= l < before.len() && before[l] == open@[k];
                    assert(before[l] < counts.len());
                }
            }
        }
        j += 1;
    }
    j
}

/// Some state of `set` accepts.
#[verus_spec(requires below_n(set@, a.accept.len() as int))]
fn accepts_any(a: &Automaton, set: &[usize]) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            below_n(set@, a.accept.len() as int),
        decreases set.len() - j,
    ))]
    while j < set.len() {
        if a.accept[set[j]] {
            return true;
        }
        j += 1;
    }
    false
}

/// Every transition's first code point, sorted, each once.
#[verus_verify]
fn alphabet(t: &Automaton) -> Vec<u32> {
    let n = t.trans.len();
    let mut total = 0usize;
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == t.trans.len(), decreases n - s))]
    while s < n {
        total = total.saturating_add(t.trans[s].len());
        s += 1;
    }
    let mut points: Vec<u32> = Vec::with_capacity(total);
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == t.trans.len(), decreases n - s))]
    while s < n {
        let ts = &t.trans[s];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases ts.len() - k))]
        while k < ts.len() {
            points.push(ts[k].0);
            k += 1;
        }
        s += 1;
    }
    points.sort_unstable();
    // `Vec::dedup`: the first of each run of equal points stays (none or one point: all of them).
    let len = points.len();
    let mut w = 1;
    let mut r = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            points.len() == len,
            1 <= w <= r,
        decreases len - r,
    ))]
    while r < len {
        if points[r] != points[w - 1] {
            let p = points[r];
            points.set(w, p);
            w += 1;
        }
        r += 1;
    }
    points.truncate(w);
    points
}

/// Per state of the total `t`, the state each point leads to: the
/// transition whose interval holds it, found by walking the state's
/// transitions along the sorted points. A tiling has a first interval, so
/// every look-up is in range (#2648).
#[verus_spec(table =>
    requires
        t.is_total(),
    ensures
        table.len() == t.accept.len(),
        forall|s: int| 0 <= s < table.len() ==> below_n(#[trigger] table[s]@, t.accept.len() as
            int),
        forall|s: int| 0 <= s < table.len() ==> (#[trigger] table[s]@).len() == points.len(),
)]
fn step_table(t: &Automaton, points: &[u32]) -> Vec<Vec<usize>> {
    proof! {
        use_type_invariant(t);
    }
    let n = t.len();
    let mut table: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == t.accept.len(),
            n == t.trans.len(),
            well_formed(t.accept@, t.trans@),
            t.is_total(),
            table.len() == s,
            s <= n,
            forall|u: int| 0 <= u < table.len() ==> below_n(#[trigger] table[u]@, n as int),
            forall|u: int| 0 <= u < table.len() ==> (#[trigger] table[u]@).len() == points.len(),
        decreases n - s,
    ))]
    while s < n {
        let ts = &t.trans[s];
        proof! {
            assert(tiles(ts@));
            assert(edges(ts@, n as int));
        }
        let mut row: Vec<usize> = Vec::with_capacity(points.len());
        let mut i = 0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ts.len() > 0,
                edges(ts@, n as int),
                k < ts.len(),
                below_n(row@, n as int),
                row.len() == i,
                i <= points.len(),
            decreases points.len() - i,
        ))]
        while i < points.len() {
            let c = points[i];
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k < ts.len(),
                decreases ts.len() - k,
            ))]
            while k + 1 < ts.len() && ts[k + 1].0 <= c {
                k += 1;
            }
            proof! {
                assert(edge(ts@[k as int], n as int));
            }
            row.push(ts[k].2);
            i += 1;
        }
        table.push(row);
        s += 1;
    }
    table
}

/// Hopcroft's refinement from acceptance, as Lucene's `minimize` runs it:
/// a worklist of splitters (a block and a point), each splitting every block
/// some of whose states, but not all, lead into it. A block is split into
/// its states that lead into the splitter and the rest, and the smaller part
/// becomes the splitter of the points not already waiting, so the work is
/// `O(width · n log n)`, where Moore's rounds took `O(width · n²)` on a chain
/// of states, as a long regexp body builds (#3487). The partition is the
/// coarsest one that respects acceptance and the transitions, the one
/// Moore's refinement gives, and the blocks are numbered in the order of
/// their first state. `None` when the work is over budget.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_verify(spinoff_prover)]
#[expect(
    clippy::too_many_lines,
    reason = "Hopcroft's refinement: the predecessor lists, the worklist and the renumbering, each loop with its invariants"
)]
#[verus_spec(r =>
    requires
        table.len() == t.accept.len(),
        t.accept.len() > 0,
        forall|s: int| 0 <= s < table.len() ==> below_n(#[trigger] table[s]@, t.accept.len() as
            int),
        forall|s: int| 0 <= s < table.len() ==> (#[trigger] table[s]@).len() == width,
    ensures
        r matches Some(b) ==> b.len() == t.accept.len() && below_n(b@, t.accept.len() as int),
)]
fn refine(t: &Automaton, table: &[Vec<usize>], width: usize, work: &mut u64) -> Option<Vec<usize>> {
    let n = t.accept.len();
    let cells = n.checked_mul(width)?;
    spend(work, cells as u64);
    if over_budget(*work) {
        return None;
    }
    // The states that lead to `q` on point `c`, as a list per cell
    // `q * width + c`: `head` holds its last transition plus one (0 for
    // none), `link` each transition's previous one in the list plus one,
    // `src` the state it leaves. A transition's predecessor in its list was
    // numbered before it, so a walk down a list ends.
    let mut head: Vec<usize> = vec![0usize; cells];
    let mut link: Vec<usize> = Vec::with_capacity(cells);
    let mut src: Vec<usize> = Vec::with_capacity(cells);
    let mut p: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == t.accept.len(),
            n == table.len(),
            cells == n * width,
            head.len() == cells,
            p <= n,
            link.len() == p * width,
            src.len() == link.len(),
            forall|k: int| 0 <= k < head.len() ==> #[trigger] head@[k] <= link.len(),
            forall|e: int| 0 <= e < link.len() ==> #[trigger] link@[e] <= e,
            below_n(src@, n as int),
            forall|s: int| 0 <= s < table.len() ==> below_n(#[trigger] table[s]@, n as int),
            forall|s: int| 0 <= s < table.len() ==> (#[trigger] table[s]@).len() == width,
        decreases n - p,
    ))]
    while p < n {
        let row = &table[p];
        let mut c: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == t.accept.len(),
                cells == n * width,
                head.len() == cells,
                p < n,
                c <= width,
                row@.len() == width,
                below_n(row@, n as int),
                link.len() == p * width + c,
                src.len() == link.len(),
                forall|k: int| 0 <= k < head.len() ==> #[trigger] head@[k] <= link.len(),
                forall|e: int| 0 <= e < link.len() ==> #[trigger] link@[e] <= e,
                below_n(src@, n as int),
            decreases width - c,
        ))]
        while c < width {
            let q = row[c];
            proof! {
                lemma_cell(q as int, c as int, n as int, width as int);
                lemma_cell(p as int, c as int, n as int, width as int);
            }
            let key = q * width + c;
            let e = link.len();
            link.push(head[key]);
            src.push(p);
            head.set(key, e + 1);
            c += 1;
        }
        proof! {
            lemma_next_row(p as int, width as int);
        }
        p += 1;
    }
    // The partition: `elems` holds the states block by block, block `b` at
    // `first[b]..past[b]`, `loc` each state's place in it and `block` its
    // block. The rejecting states come first, then the accepting ones.
    let mut elems: Vec<usize> = Vec::with_capacity(n);
    let mut block: Vec<usize> = vec![0usize; n];
    let mut group: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == t.accept.len(),
            block.len() == n,
            below_n(elems@, n as int),
            below_n(block@, 2),
        decreases 2 - group,
    ))]
    while group < 2 {
        let accepting = group == 1;
        let mut s: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == t.accept.len(),
                block.len() == n,
                below_n(elems@, n as int),
                below_n(block@, 2),
            decreases n - s,
        ))]
        while s < n {
            if t.accept[s] == accepting {
                block.set(s, group);
                elems.push(s);
            }
            s += 1;
        }
        group += 1;
    }
    let m = elems.len();
    let mut rejecting: usize = 0;
    let mut s: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == t.accept.len(),
            rejecting <= s <= n,
        decreases n - s,
    ))]
    while s < n {
        if !t.accept[s] {
            rejecting += 1;
        }
        s += 1;
    }
    if rejecting == 0 || rejecting >= m {
        // One acceptance: every state of a total automaton accepts every
        // string, or none does.
        return Some(vec![0usize; n]);
    }
    let mut loc: Vec<usize> = vec![0usize; n];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == t.accept.len(),
            elems.len() == m,
            0 < m,
            loc.len() == n,
            below_n(elems@, n as int),
            below_n(loc@, m as int),
        decreases m - i,
    ))]
    while i < m {
        loc.set(elems[i], i);
        i += 1;
    }
    let mut first: Vec<usize> = vec![0, rejecting];
    let mut past: Vec<usize> = vec![rejecting, m];
    // How many states of each block lead into the splitter at hand: they
    // are moved to the front of the block's range.
    let mut marked: Vec<usize> = vec![0, 0];
    // Whether the splitter `(b, c)` waits, at `b * width + c`.
    let mut waiting: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            waiting.len() == i * width,
            i <= 2,
        decreases 2 - i,
    ))]
    while i < 2 {
        let mut c: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                waiting.len() == i * width + c,
                c <= width,
                i < 2,
            decreases width - c,
        ))]
        while c < width {
            waiting.push(false);
            c += 1;
        }
        proof! {
            lemma_next_row(i as int, width as int);
        }
        i += 1;
    }
    // The smaller of the two blocks splits on every point.
    #[expect(
        clippy::bool_to_int_with_if,
        reason = "Verus has no specification of `usize::from(bool)`: the proof needs `smaller < 2`"
    )]
    let smaller: usize = if rejecting <= m - rejecting { 0 } else { 1 };
    let mut splitters: Vec<(usize, usize)> = Vec::new();
    let mut c: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first.len() == 2,
            waiting.len() == first.len() * width,
            smaller < 2,
            c <= width,
            forall|j: int|
                0 <= j < splitters.len() ==> (#[trigger] splitters@[j]).0 < first.len()
                    && splitters@[j].1 < width,
        decreases width - c,
    ))]
    while c < width {
        proof! {
            lemma_cell(smaller as int, c as int, 2, width as int);
        }
        waiting.set(smaller * width + c, true);
        splitters.push((smaller, c));
        c += 1;
    }
    let mut steps = 0u64;
    let mut leading: Vec<usize> = Vec::new();
    let mut touched: Vec<usize> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == t.accept.len(),
            cells == n * width,
            head.len() == cells,
            src.len() == link.len(),
            forall|k: int| 0 <= k < head.len() ==> #[trigger] head@[k] <= link.len(),
            forall|e: int| 0 <= e < link.len() ==> #[trigger] link@[e] <= e,
            below_n(src@, n as int),
            elems.len() == m,
            loc.len() == n,
            block.len() == n,
            below_n(elems@, n as int),
            below_n(loc@, m as int),
            first.len() == past.len(),
            marked.len() == first.len(),
            below_n(block@, first.len() as int),
            ranges(first@, past@, m as int),
            marks(marked@, first@, past@),
            waiting.len() == first.len() * width,
            forall|j: int|
                0 <= j < splitters.len() ==> (#[trigger] splitters@[j]).0 < first.len()
                    && splitters@[j].1 < width,
            steps <= WORK_BUDGET,
        decreases WORK_BUDGET - steps,
    ))]
    while let Some((b, c)) = splitters.pop() {
        proof_decl! { let ghost before = steps; }
        proof! {
            lemma_cell(b as int, c as int, first.len() as int, width as int);
        }
        waiting.set(b * width + c, false);
        // The states that lead into block `b` on point `c`.
        leading.clear();
        let mut i = first[b];
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == t.accept.len(),
                cells == n * width,
                head.len() == cells,
                src.len() == link.len(),
                forall|k: int| 0 <= k < head.len() ==> #[trigger] head@[k] <= link.len(),
                forall|e: int| 0 <= e < link.len() ==> #[trigger] link@[e] <= e,
                below_n(src@, n as int),
                elems.len() == m,
                below_n(elems@, n as int),
                b < first.len(),
                first.len() == past.len(),
                past@[b as int] <= m,
                c < width,
                below_n(leading@, n as int),
            decreases past[b as int] - i,
        ))]
        while i < past[b] {
            let q = elems[i];
            proof! {
                lemma_cell(q as int, c as int, n as int, width as int);
            }
            let mut at = head[q * width + c];
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    at <= link.len(),
                    src.len() == link.len(),
                    forall|e: int| 0 <= e < link.len() ==> #[trigger] link@[e] <= e,
                    below_n(src@, n as int),
                    below_n(leading@, n as int),
                decreases at,
            ))]
            while at > 0 {
                leading.push(src[at - 1]);
                at = link[at - 1];
            }
            i += 1;
        }
        let cost = ((past[b] - first[b]) as u64)
            .saturating_add(leading.len() as u64)
            .saturating_add(1);
        steps = steps.saturating_add(cost);
        spend(work, cost);
        if steps >= WORK_BUDGET || over_budget(*work) {
            return None;
        }
        // Move each such state to the front of its block's range.
        touched.clear();
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == t.accept.len(),
                elems.len() == m,
                loc.len() == n,
                block.len() == n,
                below_n(elems@, n as int),
                below_n(loc@, m as int),
                below_n(leading@, n as int),
                first.len() == past.len(),
                marked.len() == first.len(),
                below_n(block@, first.len() as int),
                below_n(touched@, first.len() as int),
                ranges(first@, past@, m as int),
                marks(marked@, first@, past@),
            decreases leading.len() - k,
        ))]
        while k < leading.len() {
            let p = leading[k];
            let y = block[p];
            if marked[y] < past[y] - first[y] {
                if marked[y] == 0 {
                    touched.push(y);
                }
                let to = first[y] + marked[y];
                let from = loc[p];
                let other = elems[to];
                elems.set(from, other);
                elems.set(to, p);
                loc.set(other, from);
                loc.set(p, to);
                marked.set(y, marked[y] + 1);
            }
            k += 1;
        }
        // Split each block some of whose states, but not all, lead in.
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == t.accept.len(),
                elems.len() == m,
                block.len() == n,
                below_n(elems@, n as int),
                first.len() == past.len(),
                marked.len() == first.len(),
                below_n(block@, first.len() as int),
                below_n(touched@, first.len() as int),
                ranges(first@, past@, m as int),
                marks(marked@, first@, past@),
                waiting.len() == first.len() * width,
                forall|j: int|
                    0 <= j < splitters.len() ==> (#[trigger] splitters@[j]).0 < first.len()
                        && splitters@[j].1 < width,
                before < steps <= WORK_BUDGET,
            decreases touched.len() - k,
        ))]
        while k < touched.len() {
            let y = touched[k];
            let moved = marked[y];
            proof! {
                assert(first@[y as int] <= past@[y as int] && past@[y as int] <= m);
                assert(moved <= past@[y as int] - first@[y as int]);
            }
            marked.set(y, 0);
            let size = past[y] - first[y];
            if moved < size {
                let cost = (moved as u64).saturating_add(width as u64);
                steps = steps.saturating_add(cost);
                spend(work, cost);
                if steps >= WORK_BUDGET || over_budget(*work) {
                    return None;
                }
                // The states that lead in become block `fresh`.
                let fresh = first.len();
                let start = first[y];
                proof_decl! { let ghost f0 = first@; }
                proof_decl! { let ghost p0 = past@; }
                proof_decl! { let ghost k0 = marked@; }
                proof! {
                    assert(ranges(f0, p0, m as int));
                    assert(marks(k0, f0, p0));
                }
                first.push(start);
                past.push(start + moved);
                marked.push(0);
                first.set(y, start + moved);
                proof! {
                    assert forall|z: int| 0 <= z < first.len() implies #[trigger] first@[z]
                        <= past@[z] && past@[z] <= m by {
                        if z < fresh && z != y {
                            assert(f0[z] == first@[z] && p0[z] == past@[z]);
                            assert(f0[z] <= p0[z] && p0[z] <= m);
                        }
                    }
                    assert forall|z: int| 0 <= z < first.len() implies #[trigger] marked@[z]
                        <= past@[z] - first@[z] by {
                        if z < fresh && z != y {
                            assert(f0[z] == first@[z] && p0[z] == past@[z]);
                            assert(k0[z] == marked@[z]);
                            assert(k0[z] <= p0[z] - f0[z]);
                        }
                    }
                    assert(ranges(first@, past@, m as int));
                    assert(marks(marked@, first@, past@));
                }
                let mut i = start;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        n == t.accept.len(),
                        elems.len() == m,
                        block.len() == n,
                        below_n(elems@, n as int),
                        start + moved <= m,
                        fresh < first.len(),
                        below_n(block@, first.len() as int),
                        ranges(first@, past@, m as int),
                        marks(marked@, first@, past@),
                    decreases start + moved - i,
                ))]
                while i < start + moved {
                    block.set(elems[i], fresh);
                    i += 1;
                }
                let mut d: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        waiting.len() == fresh * width + d,
                        d <= width,
                        ranges(first@, past@, m as int),
                        marks(marked@, first@, past@),
                    decreases width - d,
                ))]
                while d < width {
                    waiting.push(false);
                    d += 1;
                }
                proof! {
                    lemma_next_row(fresh as int, width as int);
                }
                // A waiting splitter `(y, d)` is now two; otherwise the
                // smaller part is enough.
                let mut d: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        y < fresh,
                        fresh + 1 == first.len(),
                        ranges(first@, past@, m as int),
                        marks(marked@, first@, past@),
                        waiting.len() == first.len() * width,
                        d <= width,
                        forall|j: int|
                            0 <= j < splitters.len() ==> (#[trigger] splitters@[j]).0
                                < first.len() && splitters@[j].1 < width,
                    decreases width - d,
                ))]
                while d < width {
                    proof! {
                        lemma_cell(y as int, d as int, first.len() as int, width as int);
                        lemma_cell(fresh as int, d as int, first.len() as int, width as int);
                    }
                    let pick = if waiting[y * width + d] || moved <= size - moved {
                        fresh
                    } else {
                        y
                    };
                    waiting.set(pick * width + d, true);
                    splitters.push((pick, d));
                    d += 1;
                }
            }
            k += 1;
        }
    }
    // Number the blocks in the order of their first state.
    let mut order: Vec<usize> = vec![usize::MAX; first.len()];
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut next = 0usize;
    let mut s: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == t.accept.len(),
            block.len() == n,
            below_n(block@, order.len() as int),
            out.len() == s,
            s <= n,
            next <= s,
            below_n(out@, next as int),
            forall|y: int|
                0 <= y < order.len() ==> #[trigger] order@[y] == usize::MAX || order@[y] < next,
        decreases n - s,
    ))]
    while s < n {
        let y = block[s];
        if order[y] == usize::MAX {
            order.set(y, next);
            next += 1;
        }
        out.push(order[y]);
        s += 1;
    }
    Some(out)
}

/// The state numbered for block `b`, made on its first request.
#[verus_spec(r =>
    requires
        b < old(order).len(),
        old(out).ok(),
        forall|c: int| 0 <= c < old(order).len() ==> #[trigger] old(order)@[c] == usize::MAX
            || old(order)@[c] < old(out).accept.len(),
    ensures
        final(out).ok(),
        final(order).len() == old(order).len(),
        final(out).accept.len() >= old(out).accept.len(),
        r < final(out).accept.len(),
        final(order)@[b as int] == r,
        forall|c: int| 0 <= c < final(order).len() ==> #[trigger] final(order)@[c] == usize::MAX
            || final(order)@[c] < final(out).accept.len(),
        forall|c: int|
            0 <= c < final(order).len() && old(order)@[c] != usize::MAX ==>
                #[trigger] final(order)@[c]
                == old(order)@[c],
)]
fn assign(order: &mut Vec<usize>, b: usize, out: &mut Builder, work: &mut u64) -> usize {
    if order[b] == usize::MAX {
        let s = out.create_state(work);
        order.set(b, s);
    }
    order[b]
}

/// Lucene 9's `minimize`: determinize (counting effort), then the minimal
/// DFA without its dead state, by Hopcroft's refinement as Lucene's.
#[verus_verify]
#[expect(
    clippy::too_many_lines,
    reason = "Lucene 9's `minimize` steps, each loop with its invariants"
)]
fn minimize_9(a: Automaton, work: &mut u64) -> Built {
    proof! {
        use_type_invariant(&a);
    }
    if a.len() == 0 || (!a.accept[0] && a.trans[0].is_empty()) {
        return Ok(make_empty());
    }
    let det = match determinize(a, DETERMINIZE_WORK_LIMIT, work) {
        Ok(det) => det,
        Err(Determinize::TooComplex) => return Err(Build::TooComplex),
        Err(Determinize::OverBudget) => return Err(Build::Unknown),
    };
    if is_total(&det) {
        return Ok(det);
    }
    let t = totalize(&det, work);
    proof! {
        use_type_invariant(&t);
    }
    let n = t.len();
    // Alphabet intervals: every transition start point.
    let points = alphabet(&t);
    let table = step_table(&t, &points);
    let Some(block) = refine(&t, &table, points.len(), work) else {
        return Err(Build::Unknown);
    };
    // Number blocks so the initial state's block is 0.
    let mut order: Vec<usize> = vec![usize::MAX; n];
    let mut out = Builder::new();
    assign(&mut order, block[0], &mut out, work);
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.ok(),
            n == t.accept.len(),
            order.len() == n,
            block.len() == n,
            below_n(block@, n as int),
            forall|c: int| 0 <= c < n ==> #[trigger] order@[c] == usize::MAX || order@[c]
                < out.accept.len(),
            forall|u: int| 0 <= u < s ==> #[trigger] order@[block@[u] as int] != usize::MAX,
        decreases n - s,
    ))]
    while s < n {
        proof_decl! { let ghost before = order@; }
        let from = assign(&mut order, block[s], &mut out, work);
        out.set_accept(from, t.accept[s]);
        proof! {
            assert forall|u: int| 0 <= u < s + 1 implies #[trigger] order@[block@[u] as int]
                != usize::MAX by {
                if u < s {
                    assert(before[block@[u] as int] != usize::MAX);
                }
            }
        }
        s += 1;
    }
    let size = out.len();
    let mut done: Vec<bool> = vec![false; size];
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.ok(),
            out.accept.len() == size,
            done.len() == size,
            n == t.trans.len(),
            well_formed(t.accept@, t.trans@),
            order.len() == n,
            block.len() == n,
            below_n(block@, n as int),
            forall|u: int| 0 <= u < n ==> #[trigger] order@[block@[u] as int] < size,
        decreases n - s,
    ))]
    while s < n {
        let from = order[block[s]];
        if !done[from] {
            done.set(from, true);
            let ts = &t.trans[s];
            proof! {
                assert(edges(ts@, n as int));
            }
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    out.ok(),
                    out.accept.len() == size,
                    from < size,
                    edges(ts@, n as int),
                    order.len() == n,
                    block.len() == n,
                    below_n(block@, n as int),
                    forall|u: int| 0 <= u < n ==> #[trigger] order@[block@[u] as int] < size,
                decreases ts.len() - k,
            ))]
            while k < ts.len() {
                let (min, max, d) = ts[k];
                proof! {
                    assert(edge(ts@[k as int], n as int));
                }
                let to = order[block[d]];
                out.add(from, to, min, max, work);
                k += 1;
            }
        }
        s += 1;
    }
    Ok(remove_dead_states(out.finish(work), work))
}

#[verus_verify]
impl Builder {
    /// Lucene's `finishState` on every state: merge touching ranges to the
    /// same state, then sort by label.
    #[verus_spec(r =>
        requires
            self.ok(),
        ensures
            r.accept@ == self.accept@,
            r.trans.len() == self.trans.len(),
    )]
    fn finish(self, work: &mut u64) -> Automaton {
        spend(work, self.transitions());
        let accept = self.accept;
        let mut trans = self.trans;
        let n = trans.len();
        let mut s = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == trans.len(),
                n == accept.len(),
                forall|t: int| 0 <= t < n ==> edges(#[trigger] trans[t]@, n as int),
                forall|t: int| 0 <= t < s ==> by_start(#[trigger] trans[t]@),
            decreases n - s,
        ))]
        while s < n {
            proof_decl! { let ghost before = trans@; }
            proof_with! { Ghost(n as int) }
            let merged = finish_state(&mut trans[s]);
            trans.set(s, merged);
            proof! {
                assert forall|t: int| 0 <= t < n implies edges(#[trigger] trans[t]@, n as int) by {
                    if t != s {
                        assert(trans[t]@ == before[t]@);
                    }
                }
            }
            s += 1;
        }
        Automaton { accept, trans }
    }
}

/// Lucene's `finishState`: `ts` sorted by destination, touching ranges to
/// the same state merged, the result sorted by label (min, max, dest).
#[verus_spec(r =>
    with
        Ghost(n): Ghost<int>
    requires
        edges(old(ts)@, n),
    ensures
        edges(r@, n),
        by_start(r@),
)]
fn finish_state(ts: &mut [Edge]) -> Vec<Edge> {
    proof! { broadcast use vstd::laws_cmp::group_laws_cmp, vstd::seq_lib::group_to_multiset_ensures; }

    proof_decl! { let ghost before = ts@; }
    ts.sort_by_key(
        #[cfg_attr(verus_keep_ghost, verus_spec(k => ensures k == (t.2, t.0, t.1)))]
        |t: &Edge| -> (usize, u32, u32) { (t.2, t.0, t.1) },
    );
    proof! {
        assert forall|k: int| 0 <= k < ts@.len() implies edge(#[trigger] ts@[k], n) by {
            assert(ts@.contains(ts@[k]));
            assert(before.to_multiset().count(ts@[k]) > 0);
            assert(before.contains(ts@[k]));
        }
    }
    let mut merged: Vec<Edge> = Vec::with_capacity(ts.len());
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            edges(ts@, n),
            edges(merged@, n),
        decreases ts.len() - k,
    ))]
    while k < ts.len() {
        let (min, max, d) = ts[k];
        let last = merged.len();
        let mut joined = false;
        if last > 0 {
            let (lmin, lmax, ld) = merged[last - 1];
            if ld == d && min <= lmax + 1 {
                merged.set(last - 1, (lmin, lmax.max(max), ld));
                joined = true;
            }
        }
        if !joined {
            merged.push((min, max, d));
        }
        proof! {
            assert(edge(ts@[k as int], n));
        }
        k += 1;
    }
    proof_decl! { let ghost unsorted = merged@; }
    // The order (min, max, dest): `merged` is in `dest` order, which a stable
    // sort keeps between equal ranges. A state after a chain of operands has
    // thousands of transitions over a handful of ranges, sorted by those in
    // `n` passes' worth of work where all three fields cost `n log n` (#5467).
    merged.sort_by_key(edge_range);
    proof! {
        assert forall|k: int| 0 <= k < merged@.len() implies edge(#[trigger] merged@[k], n) by {
            assert(merged@.contains(merged@[k]));
            assert(unsorted.to_multiset().count(merged@[k]) > 0);
            assert(unsorted.contains(merged@[k]));
        }
        assert forall|k: int, l: int|
            #![trigger merged@[k], merged@[l]]
            0 <= k < l < merged@.len() implies merged@[k].0 <= merged@[l].0 by {
            let (x, y) = (merged@[k], merged@[l]);
            assert(edge_range.ensures((&x,), (x.0, x.1)));
            assert(edge_range.ensures((&y,), (y.0, y.1)));
            assert(vstd::std_specs::slice::key_le(edge_range, x, y));
        }
    }
    merged
}

/// [`finish_state`]'s second sort key: the transition's code points.
#[verus_spec(k => ensures k == (t.0, t.1))]
fn edge_range(t: &Edge) -> (u32, u32) {
    (t.0, t.1)
}

/// [`sort_points`]' sort key: the code point.
#[verus_spec(k => ensures k == p.0)]
fn point_code(p: &Point) -> u64 {
    p.0
}

/// `points` sorted by code point alone. [`apply`] reads only the points of one
/// code point together, and their order among themselves changes nothing: a
/// close (`max + 1`) follows its open (`min`) at a strictly later code point,
/// because every `edge` has `min <= max`, so a count never goes below zero
/// within a code point and ends the same in any order. So the destinations and
/// signs are not compared: with few distinct code points, as a set's
/// transitions usually have, the sort's partitions put equal keys aside at once
/// instead of ordering every destination (#3351).
#[verus_spec(
    with
        Ghost(n): Ghost<int>
    requires
        points_ok(old(points)@, n),
    ensures
        points_ok(final(points)@, n),
        by_point(final(points)@),
)]
fn sort_points(points: &mut [Point]) {
    proof! { broadcast use vstd::laws_cmp::group_laws_cmp, vstd::seq_lib::group_to_multiset_ensures; }

    proof_decl! { let ghost before = points@; }
    points.sort_unstable_by_key(point_code);
    proof! {
        assert forall|k: int| 0 <= k < points@.len() implies point_ok(#[trigger] points@[k], n) by {
            assert(points@.contains(points@[k]));
            assert(before.to_multiset().count(points@[k]) > 0);
            assert(before.contains(points@[k]));
        }
        assert forall|k: int, l: int|
            #![trigger points@[k], points@[l]]
            0 <= k < l < points@.len() implies points@[k].0 <= points@[l].0 by {
            let (x, y) = (points@[k], points@[l]);
            assert(point_code.ensures((&x,), x.0));
            assert(point_code.ensures((&y,), y.0));
            assert(vstd::std_specs::slice::key_le(point_code, x, y));
        }
    }
}

/// Lucene's subset construction. The effort is the size of every state set
/// it visits; it fails when that reaches ten times `limit`. What it builds
/// is deterministic (#2648): each state's transitions are emitted in the
/// order of their code points, between consecutive end points.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_verify(spinoff_prover)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "u32 interval ends widened to u64 for `max + 1`; each emitted end is a code point (proved)"
)]
#[expect(
    clippy::too_many_lines,
    reason = "the subset construction, with the invariants that make its states deterministic"
)]
#[verus_spec(r => ensures r matches Ok(d) ==> d.is_det())]
fn determinize(a: Automaton, limit: u64, work: &mut u64) -> Result<Automaton, Determinize> {
    if a.is_deterministic() {
        return Ok(a);
    }
    proof! {
        use_type_invariant(&a);
    }
    let n = a.len();
    let effort_limit = limit.saturating_mul(10);
    let mut effort = 0u64;
    let mut out = Builder::new();
    let mut ids: Table<Vec<usize>, usize> = Table::new();
    let mut queue: std::collections::VecDeque<(Vec<usize>, usize)> =
        std::collections::VecDeque::new();
    out.create_state(work);
    out.set_accept(0, a.accept[0]);
    ids.insert(vec![0], 0);
    queue.push_back((vec![0], 0));
    // Per state of `a`: how many intervals to it are open; `open` holds
    // those with a count, in order.
    let mut counts: Vec<u32> = vec![0u32; n];
    let mut open: Vec<usize> = Vec::new();
    let mut points: Vec<Point> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.ok(),
            out.accept.len() >= 1,
            all_det(out.trans@),
            queue_ok(queue@, out.trans@, n as int),
            forall|k: Vec<usize>| #[trigger] ids@.contains_key(k) ==> ids@[k] < out.accept.len(),
            counts.len() == n,
            ascending(open@),
            below_n(open@, n as int),
            effort <= effort_limit,
        decreases effort_limit - effort,
    ))]
    while let Some((set, r)) = queue.pop_front() {
        proof! {
            assert forall|j: int| 0 <= j < queue@.len() implies (#[trigger] queue@[j]).1 != r by {}
        }
        effort = effort.saturating_add(set.len() as u64);
        if effort >= effort_limit {
            return Err(Determinize::TooComplex);
        }
        spend(work, set.len() as u64);
        if over_budget(*work) {
            return Err(Determinize::OverBudget);
        }
        end_points(&a, &set, &mut points);
        if points.is_empty() {
            continue;
        }
        spend(work, points.len() as u64);
        if over_budget(*work) {
            return Err(Determinize::OverBudget);
        }
        proof_with! { Ghost(n as int) }
        sort_points(&mut points);
        reset(&mut counts, &mut open);
        let mut last = 0u64;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                out.ok(),
                out.accept.len() >= 1,
                (r as int) < out.accept.len(),
                forall|t: int|
                    0 <= t < out.trans.len() && t != r ==> deterministic(#[trigger] out.trans[t]@),
                deterministic(out.trans[r as int]@),
                out.trans[r as int]@.len() > 0 ==> (out.trans[r as int]@.last().1 as int) < last,
                queue_ok(queue@, out.trans@, n as int),
                forall|j: int| 0 <= j < queue@.len() ==> (#[trigger] queue@[j]).1 != r,
                forall|k: Vec<usize>| #[trigger]
                    ids@.contains_key(k) ==> ids@[k] < out.accept.len(),
                counts.len() == n,
                ascending(open@),
                below_n(open@, n as int),
                points_ok(points@, n as int),
                by_point(points@),
                i <= points.len(),
                i == 0 ==> open@.len() == 0 && last == 0,
                i > 0 ==> last == points@[i - 1].0,
                0 < i < points.len() ==> points@[i as int].0 != points@[i - 1].0,
            decreases points.len() - i,
        ))]
        while i < points.len() {
            let point = points[i].0;
            proof! {
                assert(point_ok(points@[i as int], n as int));
                if i > 0 {
                    assert(points@[i - 1].0 <= points@[i as int].0);
                }
            }
            if !open.is_empty() {
                let q = match ids.get_set(open.as_slice()) {
                    Some(q) => q,
                    None => {
                        proof_decl! { let ghost before = out.trans@; }
                        let q = out.create_state(work);
                        out.set_accept(q, accepts_any(&a, &open));
                        let target = open.clone();
                        proof! {
                            assert(target@ =~= open@);
                        }
                        ids.insert(target.clone(), q);
                        proof_decl! { let ghost qb = queue@; }
                        queue.push_back((target, q));
                        proof! {
                            assert forall|t: int|
                                0 <= t < before.len() implies #[trigger] out.trans[t]@
                                == before[t]@ by {}
                            let qq = queue@;
                            assert forall|j: int, k: int|
                                #![trigger qq[j], qq[k]]
                                0 <= j < k < qq.len() implies qq[j].1 != qq[k].1 by {
                                if k == qq.len() - 1 {
                                    assert(qq[j] == qb[j]);
                                }
                            }
                            assert forall|j: int| 0 <= j < qq.len() implies out.trans[(
                            #[trigger] qq[j]).1 as int]@.len() == 0 by {
                                if j < qq.len() - 1 {
                                    assert(qq[j] == qb[j]);
                                }
                            }
                        }
                        q
                    }
                };
                proof_decl! { let ghost before = out.trans@; }
                out.add(r, q, last as u32, (point - 1) as u32, work);
                proof! {
                    assert forall|t: int|
                        0 <= t < out.trans.len() && t != r implies #[trigger] out.trans[t]@
                        == before[t]@ by {}
                }
            }
            i = apply(&points, i, &mut counts, &mut open);
            last = point;
        }
    }
    proof! {
        assert forall|t: int| 0 <= t < out.trans.len() implies raw_det(
            #[trigger] out.trans[t]@,
            out.trans.len() as int,
        ) by {
            assert(deterministic(out.trans[t]@));
        }
    }
    Ok(out.finish_det(work))
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A transition: the code points `min..=max` lead to state `to`, as
/// `(min, max, to)`.
type Edge = (u32, u32, usize);

/// `t` leads to one of `n` states on a non-empty interval of code points.
spec fn edge(t: Edge, n: int) -> bool {
    &&& (t.2 as int) < n
    &&& t.0 <= t.1
    &&& t.1 <= MAX_CODE_POINT
}

/// Every transition of `ts` is an `edge` to one of `n` states.
spec fn edges(ts: Seq<Edge>, n: int) -> bool {
    forall|k: int| 0 <= k < ts.len() ==> edge(#[trigger] ts[k], n)
}

/// A state's transitions in the order of their first code point.
spec fn by_start(ts: Seq<Edge>) -> bool {
    forall|k: int, l: int| #![trigger ts[k], ts[l]] 0 <= k < l < ts.len() ==> ts[k].0 <= ts[l].0
}

/// No code point goes two ways: each interval ends before the next starts.
spec fn deterministic(ts: Seq<Edge>) -> bool {
    forall|k: int| #![trigger ts[k]] 0 <= k && k + 1 < ts.len() ==> ts[k].1 < ts[k + 1].0
}

/// The intervals cover `0..=MAX_CODE_POINT` in order, each starting right
/// after the one before ends.
spec fn tiles(ts: Seq<Edge>) -> bool {
    &&& ts.len() > 0
    &&& ts[0].0 == MIN_CODE_POINT
    &&& ts[ts.len() - 1].1 == MAX_CODE_POINT
    &&& forall|k: int| #![trigger ts[k]] 0 <= k && k + 1 < ts.len() ==> ts[k + 1].0 == ts[k].1 + 1
}

/// Code point `c` has a transition in `ts`.
spec fn covers(ts: Seq<Edge>, c: int) -> bool {
    exists|k: int| 0 <= k < ts.len() && (#[trigger] ts[k]).0 <= c && c <= ts[k].1
}

/// An automaton's states and transitions, as `Automaton`'s type invariant
/// states them: one acceptance per state, every transition an `edge`, each
/// state's `by_start`.
spec fn well_formed(accept: Seq<bool>, trans: Seq<Vec<Edge>>) -> bool {
    &&& accept.len() == trans.len()
    &&& forall|s: int| 0 <= s < trans.len() ==> edges(#[trigger] trans[s]@, trans.len() as int)
    &&& forall|s: int| 0 <= s < trans.len() ==> by_start(#[trigger] trans[s]@)
}

/// How many of `v` are `true`.
spec fn trues(v: Seq<bool>) -> int
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        trues(v.drop_last()) + if v.last() {
            1int
        } else {
            0
        }
    }
}

/// `trues` is between 0 and the length.
proof fn lemma_trues_bound(v: Seq<bool>)
    ensures
        0 <= trues(v) <= v.len(),
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_trues_bound(v.drop_last());
    }
}

/// Setting a `false` to `true` adds one to `trues`.
proof fn lemma_trues_set(v: Seq<bool>, i: int)
    requires
        0 <= i < v.len(),
        !v[i],
    ensures
        trues(v.update(i, true)) == trues(v) + 1,
    decreases v.len(),
{
    let w = v.update(i, true);
    if i == v.len() - 1 {
        assert(w.drop_last() =~= v.drop_last());
    } else {
        assert(w.drop_last() =~= v.drop_last().update(i, true));
        lemma_trues_set(v.drop_last(), i);
    }
}

/// Deterministic transitions, each on a non-empty interval, start in order:
/// a chain from `k` to `l`.
proof fn lemma_det_chain(ts: Seq<Edge>, k: int, l: int)
    requires
        deterministic(ts),
        forall|j: int| 0 <= j < ts.len() ==> (#[trigger] ts[j]).0 <= ts[j].1,
        0 <= k <= l < ts.len(),
    ensures
        ts[k].0 <= ts[l].0,
    decreases l - k,
{
    if k < l {
        lemma_det_chain(ts, k + 1, l);
        assert(ts[k].1 < ts[k + 1].0);
    }
}

/// Deterministic transitions, each on a non-empty interval, are `by_start`.
proof fn lemma_det_by_start(ts: Seq<Edge>)
    requires
        deterministic(ts),
        forall|j: int| 0 <= j < ts.len() ==> (#[trigger] ts[j]).0 <= ts[j].1,
    ensures
        by_start(ts),
{
    assert forall|k: int, l: int| #![trigger ts[k], ts[l]] 0 <= k < l < ts.len() implies ts[k].0
        <= ts[l].0 by {
        lemma_det_chain(ts, k, l);
    }
}

/// A tiling is deterministic.
proof fn lemma_tiles_det(ts: Seq<Edge>)
    requires
        tiles(ts),
    ensures
        deterministic(ts),
{
    assert forall|k: int| #![trigger ts[k]] 0 <= k && k + 1 < ts.len() implies ts[k].1 < ts[k
        + 1].0 by {
        assert(ts[k + 1].0 == ts[k].1 + 1);
    }
}

/// A tiling covers every code point up to the end of its `j`th interval.
proof fn lemma_tiles_prefix(ts: Seq<Edge>, j: int)
    requires
        tiles(ts),
        0 <= j < ts.len(),
    ensures
        forall|c: int| MIN_CODE_POINT <= c <= ts[j].1 ==> #[trigger] covers(ts, c),
    decreases j,
{
    if j > 0 {
        lemma_tiles_prefix(ts, j - 1);
        assert forall|c: int| MIN_CODE_POINT <= c <= ts[j].1 implies #[trigger] covers(ts, c) by {
            if c > ts[j - 1].1 {
                assert(ts[j].0 == ts[j - 1].1 + 1);
                assert(ts[j].0 <= c <= ts[j].1);
            }
        }
    } else {
        assert forall|c: int| MIN_CODE_POINT <= c <= ts[j].1 implies #[trigger] covers(ts, c) by {
            assert(ts[0].0 <= c <= ts[0].1);
        }
    }
}

/// A tiling covers every code point (#2648: `totalize`'s states do).
proof fn lemma_tiles_cover(ts: Seq<Edge>)
    requires
        tiles(ts),
    ensures
        forall|c: int| MIN_CODE_POINT <= c <= MAX_CODE_POINT ==> #[trigger] covers(ts, c),
{
    lemma_tiles_prefix(ts, ts.len() - 1);
}

impl Automaton {
    /// Every automaton is `well_formed`.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        well_formed(self.accept@, self.trans@)
    }

    /// Every state's transitions are `deterministic`.
    spec fn is_det(&self) -> bool {
        forall|s: int| 0 <= s < self.trans.len() ==> deterministic(#[trigger] self.trans[s]@)
    }

    /// Every state's transitions `tiles` the code points.
    spec fn is_total(&self) -> bool {
        forall|s: int| 0 <= s < self.trans.len() ==> tiles(#[trigger] self.trans[s]@)
    }
}

type Built = Result<Automaton, Build>;

impl Builder {
    /// One acceptance per state, every transition an `edge`.
    spec fn ok(&self) -> bool {
        &&& self.accept.len() == self.trans.len()
        &&& forall|s: int|
            0 <= s < self.trans.len() ==> edges(#[trigger] self.trans[s]@, self.trans.len() as int)
    }
}

/// A state's transitions `finish_det` takes: `edges` to one of `n` states,
/// `deterministic`.
spec fn raw_det(ts: Seq<Edge>, n: int) -> bool {
    edges(ts, n) && deterministic(ts)
}

/// What `merge_runs` makes of `ts`: `edges` to one of `n` states,
/// `deterministic` and `by_start`, a tiling when `ts` is one.
spec fn merged_det(ts: Seq<Edge>, r: Seq<Edge>, n: int) -> bool {
    &&& edges(r, n)
    &&& deterministic(r)
    &&& by_start(r)
    &&& tiles(ts) ==> tiles(r)
}

/// What a [`Table`] holds.
uninterp spec fn table_view<K, V>(t: &Table<K, V>) -> Map<K, V>;

impl<K, V> View for Table<K, V> {
    type V = Map<K, V>;

    closed spec fn view(&self) -> Map<K, V> {
        table_view(self)
    }
}

/// `v` is strictly increasing.
spec fn ascending(v: Seq<usize>) -> bool {
    forall|j: int, k: int| #![trigger v[j], v[k]] 0 <= j < k < v.len() ==> v[j] < v[k]
}

/// `i` splits `c` at `s`: every element before it is below `s`, none from
/// it on.
spec fn splits(c: Seq<usize>, s: int, i: int) -> bool {
    &&& 0 <= i <= c.len()
    &&& forall|j: int| 0 <= j < i ==> #[trigger] c[j] < s
    &&& forall|j: int| i <= j < c.len() ==> #[trigger] c[j] >= s
}

/// Where `s` splits `c`.
spec fn below(c: Seq<usize>, s: int) -> int {
    choose|i: int| splits(c, s, i)
}

/// A split is unique.
proof fn lemma_below(c: Seq<usize>, s: int, i: int)
    requires
        splits(c, s, i),
    ensures
        below(c, s) == i,
{
    let k = below(c, s);
    assert(splits(c, s, k));
    if k < i {
        assert(c[k] < s);
    } else if k > i {
        assert(c[i] < s);
    }
}

/// Lucene's renumbering in `mergeAcceptStatesWithNoTransition`: the states
/// of `c` become its first, the rest close up.
spec fn remap_spec(c: Seq<usize>, s: int) -> int {
    let i = below(c, s);
    if i < c.len() && c[i] == s {
        c[0] as int
    } else if i <= 1 {
        s
    } else {
        s - (i - 1)
    }
}

/// `c` is strictly increasing, each element at least its index.
spec fn merge_set(c: Seq<usize>) -> bool {
    &&& c.len() > 0
    &&& ascending(c)
    &&& forall|j: int| 0 <= j < c.len() ==> j <= #[trigger] c[j]
}

/// `stack`'s entries: states on the path, none visited, each at most its
/// transitions in, all distinct.
spec fn walk(
    a: &Automaton,
    stack: Seq<(usize, usize)>,
    path: Seq<bool>,
    visited: Seq<bool>,
) -> bool {
    &&& forall|j: int| 0 <= j < stack.len() ==> (#[trigger] stack[j]).0 < a.trans.len()
    &&& forall|j: int|
        0 <= j < stack.len() ==> (#[trigger] stack[j]).1 <= a.trans[stack[j].0 as int].len()
    &&& forall|j: int| 0 <= j < stack.len() ==> path[(#[trigger] stack[j]).0 as int]
    &&& forall|j: int| 0 <= j < stack.len() ==> !visited[(#[trigger] stack[j]).0 as int]
    &&& forall|j: int, k: int|
        #![trigger stack[j], stack[k]]
        0 <= j < k < stack.len() ==> stack[j].0 != stack[k].0
}

/// What is left of the top state's transitions.
spec fn left(a: &Automaton, stack: Seq<(usize, usize)>) -> int {
    if stack.len() > 0 {
        a.trans[stack.last().0 as int].len() - stack.last().1
    } else {
        0
    }
}

/// How many states `list[..k]` has together.
spec fn states(list: Seq<Automaton>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        states(list, k - 1) + list[k - 1].accept.len()
    }
}

/// `states` grows with `k`.
proof fn lemma_states_mono(list: Seq<Automaton>, j: int, k: int)
    requires
        0 <= j <= k,
    ensures
        states(list, j) <= states(list, k),
    decreases k - j,
{
    if j < k {
        lemma_states_mono(list, j, k - 1);
    }
}

/// `ts` tiles the code points below `hi`: empty when `hi` is 0, else from
/// the first code point to `hi - 1`, each interval right after the one
/// before.
spec fn tiles_to(ts: Seq<Edge>, hi: int) -> bool {
    &&& ts.len() == 0 ==> hi == 0
    &&& ts.len() > 0 ==> ts[0].0 == MIN_CODE_POINT && ts[ts.len() - 1].1 + 1 == hi
    &&& forall|k: int| #![trigger ts[k]] 0 <= k && k + 1 < ts.len() ==> ts[k + 1].0 == ts[k].1 + 1
}

/// A queued pair of states: of `a1` (`n1` states), of `a2` (`n2`) and of
/// the product, which has `m` states.
spec fn pair_ok(p: (usize, usize, usize), n1: int, n2: int, m: int) -> bool {
    &&& (p.0 as int) < n1
    &&& (p.1 as int) < n2
    &&& (p.2 as int) < m
}

/// A transition's end point in `determinize`: the code point, the
/// destination, and `1` where it opens or `-1` right after it closes.
type Point = (u64, usize, i32);

/// Every element of `v` is below `n`.
spec fn below_n(v: Seq<usize>, n: int) -> bool {
    forall|j: int| 0 <= j < v.len() ==> (#[trigger] v[j] as int) < n
}

/// `p` is at most one past the last code point, to one of `n` states.
spec fn point_ok(p: Point, n: int) -> bool {
    &&& p.0 <= MAX_CODE_POINT + 1
    &&& (p.1 as int) < n
}

spec fn points_ok(ps: Seq<Point>, n: int) -> bool {
    forall|k: int| 0 <= k < ps.len() ==> point_ok(#[trigger] ps[k], n)
}

/// The points in the order of their code points.
spec fn by_point(ps: Seq<Point>) -> bool {
    forall|k: int, l: int| #![trigger ps[k], ps[l]] 0 <= k < l < ps.len() ==> ps[k].0 <= ps[l].0
}

/// The queued state sets, each with its state of the determinized
/// automaton (of `trans`): non-empty sets of `n` states, each state still
/// without transitions, no state twice.
spec fn queue_ok(q: Seq<(Vec<usize>, usize)>, trans: Seq<Vec<Edge>>, n: int) -> bool {
    &&& forall|j: int| 0 <= j < q.len() ==> (#[trigger] q[j]).0@.len() > 0
    &&& forall|j: int| 0 <= j < q.len() ==> below_n((#[trigger] q[j]).0@, n)
    &&& forall|j: int| 0 <= j < q.len() ==> ((#[trigger] q[j]).1 as int) < trans.len()
    &&& forall|j: int| 0 <= j < q.len() ==> trans[(#[trigger] q[j]).1 as int]@.len() == 0
    &&& forall|j: int, k: int| #![trigger q[j], q[k]] 0 <= j < k < q.len() ==> q[j].1 != q[k].1
}

/// Every state's transitions are `deterministic`.
spec fn all_det(trans: Seq<Vec<Edge>>) -> bool {
    forall|t: int| 0 <= t < trans.len() ==> deterministic(#[trigger] trans[t]@)
}

/// `row * cols + col` names one of `rows * cols` cells.
proof fn lemma_cell(row: int, col: int, rows: int, cols: int)
    requires
        0 <= row < rows,
        0 <= col < cols,
    ensures
        0 <= row * cols + col < rows * cols,
        row * cols + cols == (row + 1) * cols,
{
    assert(row * cols + col < rows * cols) by (nonlinear_arith)
        requires
            0 <= row < rows,
            0 <= col < cols,
    ;
    assert(0 <= row * cols) by (nonlinear_arith)
        requires
            0 <= row,
            0 <= cols,
    ;
    assert(row * cols + cols == (row + 1) * cols) by (nonlinear_arith);
}

/// `rows * cols + cols` is `(rows + 1) * cols`.
proof fn lemma_next_row(rows: int, cols: int)
    ensures
        rows * cols + cols == (rows + 1) * cols,
{
    assert(rows * cols + cols == (rows + 1) * cols) by (nonlinear_arith);
}

/// Each of the blocks `first.len()` names holds the places
/// `first[y]..past[y]` of a list of `m`.
spec fn ranges(first: Seq<usize>, past: Seq<usize>, m: int) -> bool {
    &&& first.len() == past.len()
    &&& forall|y: int| 0 <= y < first.len() ==> #[trigger] first[y] <= past[y] && past[y] <= m
}

/// No block has more states marked than it holds.
spec fn marks(marked: Seq<usize>, first: Seq<usize>, past: Seq<usize>) -> bool {
    &&& marked.len() == first.len()
    &&& forall|y: int| 0 <= y < first.len() ==> #[trigger] marked[y] <= past[y] - first[y]
}

} // verus!

/// The next operand automaton [`Re::build`] handed over.
fn next(it: &mut std::vec::IntoIter<Automaton>) -> Built {
    it.next().ok_or(Build::Unknown)
}

impl Re {
    /// The automaton Lucene 10 (`stack` [`Stack::Es9`]) or Lucene 9
    /// ([`Stack::Es8`]) builds. A post-order loop over an explicit stack,
    /// operands left to right as the recursive original evaluated them, so
    /// a tree as deep as [`MAX_DEPTH`] costs heap, not call stack.
    fn build(&self, stack: Stack, work: &mut u64) -> Built {
        enum Task<'r> {
            Visit(&'r Re),
            Combine(&'r Re, usize),
        }
        let mut tasks = vec![Task::Visit(self)];
        let mut done: Vec<Automaton> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(re) => {
                    let operands = re.operands();
                    if operands.is_empty() {
                        done.push(re.build_leaf(work)?);
                    } else {
                        tasks.push(Task::Combine(re, operands.len()));
                        tasks.extend(operands.into_iter().rev().map(Task::Visit));
                    }
                }
                Task::Combine(re, n) => {
                    let parts = done.split_off(done.len().saturating_sub(n));
                    done.push(match stack {
                        Stack::Es9 => re.combine(parts, work)?,
                        Stack::Es8 => re.combine_9(parts, work)?,
                    });
                }
            }
        }
        done.pop().ok_or(Build::Unknown)
    }

    /// What [`Re::build`] builds this node from: a `|` or concatenation
    /// chain's leaves, another node's children, nothing for a leaf.
    fn operands(&self) -> Vec<&Re> {
        let mut out = Vec::new();
        match self {
            Re::Union(..) => self.leaves(&mut out, true),
            Re::Concat(..) => self.leaves(&mut out, false),
            _ => out.extend(self.children().into_iter().flatten()),
        }
        out
    }

    /// A node without operands, alike in both stacks.
    fn build_leaf(&self, work: &mut u64) -> Built {
        let a = match self {
            Re::Char(c) => make_class(&[(*c, *c)], work)?,
            Re::CharRange(a, b) => make_class(&[(*a, *b)], work)?,
            Re::CharClass(ranges) => make_class(ranges, work)?,
            Re::AnyChar => make_class(&[(MIN_CODE_POINT, MAX_CODE_POINT)], work)?,
            Re::Empty => make_empty(),
            Re::Str(s) => make_string(s, work)?,
            Re::AnyString => make_any_string(work),
            Re::Interval(interval) => make_interval(*interval, work)?,
            _ => return Err(Build::Unknown),
        };
        a.guard(*work)
    }

    /// Lucene 10: this node over its operands' automata.
    fn combine(&self, parts: Vec<Automaton>, work: &mut u64) -> Built {
        let mut it = parts.into_iter();
        let a = match self {
            Re::Union(..) => union(&it.collect::<Vec<_>>(), work)?,
            Re::Concat(..) => concatenate(&it.collect::<Vec<_>>(), work)?,
            Re::Intersection(..) => intersection(&next(&mut it)?, &next(&mut it)?, work)?,
            Re::Optional(_) => optional(next(&mut it)?, work),
            Re::Repeat(_) => repeat_star(next(&mut it)?, work),
            Re::RepeatMin(_, n) => repeat_min(next(&mut it)?, *n, work)?,
            Re::RepeatMinMax(_, n, m) => repeat_min_max(next(&mut it)?, *n, *m, work)?,
            Re::Complement(_) => complement(next(&mut it)?, u64::MAX / 10, work)?,
            Re::DeprecatedComplement(_) => {
                complement(next(&mut it)?, DETERMINIZE_WORK_LIMIT, work)?
            }
            _ => return Err(Build::Unknown),
        };
        a.guard(*work)
    }

    /// Lucene 9: this node over its operands' automata, minimized as
    /// Lucene 9 minimizes after each operation.
    fn combine_9(&self, parts: Vec<Automaton>, work: &mut u64) -> Built {
        let mut it = parts.into_iter();
        let a = match self {
            Re::Union(..) => minimize_9(union_9(&it.collect::<Vec<_>>(), work)?, work)?,
            Re::Concat(..) => minimize_9(concatenate_9(&it.collect::<Vec<_>>(), work)?, work)?,
            Re::Intersection(..) => {
                minimize_9(intersection(&next(&mut it)?, &next(&mut it)?, work)?, work)?
            }
            Re::Optional(_) => minimize_9(optional_9(next(&mut it)?, work), work)?,
            Re::Repeat(_) => minimize_9(repeat_star_9(next(&mut it)?, work), work)?,
            Re::RepeatMin(_, n) => {
                let a = next(&mut it)?;
                if (a.len() as u64).saturating_sub(1) * u64::from(*n) > DETERMINIZE_WORK_LIMIT {
                    return Err(Build::TooComplex);
                }
                minimize_9(repeat_min_9(a, *n, work)?, work)?
            }
            Re::RepeatMinMax(_, n, m) => {
                let a = next(&mut it)?;
                if (a.len() as u64).saturating_sub(1) * u64::from(*m) > DETERMINIZE_WORK_LIMIT {
                    return Err(Build::TooComplex);
                }
                repeat_min_max_9(a, *n, *m, work)?
            }
            Re::Complement(_) | Re::DeprecatedComplement(_) => minimize_9(
                complement(next(&mut it)?, DETERMINIZE_WORK_LIMIT, work)?,
                work,
            )?,
            _ => return Err(Build::Unknown),
        };
        a.guard(*work)
    }

    /// The operands of a `|` (`union`) or concatenation chain, left to
    /// right: a loop, as a chain is as long as its input.
    fn leaves<'r>(&'r self, out: &mut Vec<&'r Re>, union: bool) {
        let mut stack = vec![self];
        while let Some(re) = stack.pop() {
            match (re, union) {
                (Re::Union(a, b), true) | (Re::Concat(a, b), false) => {
                    stack.push(b);
                    stack.push(a);
                }
                _ => out.push(re),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn invalid(re: &str) -> bool {
        matches!(check(re, Stack::Es9), Verdict::Invalid { .. })
    }

    /// The stable sort by the range alone keeps the `dest` order the merge
    /// left between equal ranges: (min, max, dest), as Lucene's `finishState`.
    #[test]
    fn a_states_transitions_end_in_the_order_of_min_max_dest() {
        let mut ts = vec![
            (6, 9, 2),
            (0, 3, 2),
            (6, 9, 0),
            (4, 4, 2),
            (0, 3, 1),
            (0, 1, 0),
        ];
        assert_eq!(
            finish_state(&mut ts),
            [(0, 1, 0), (0, 3, 1), (0, 4, 2), (6, 9, 0), (6, 9, 2)]
        );
    }

    #[test]
    fn lucene_syntax_is_its_own() {
        for ok in [
            "",
            "abc",
            "a.c",
            "(a|b)+",
            "[a-z]{2,5}",
            "[^0-9]*",
            "\\d+\\s\\w",
            "a{3}",
            "a{3,}",
            "(?i)foo",
            "(?:a|b)",
            "^start$",
            "<1-100>",
            "@&~(abc)",
            "#",
            "\"quoted*\"",
            "a&&b",
            "[]a]",
            "\\.\\/\\-",
            "()",
            "a|*",
        ] {
            assert_eq!(check(ok, Stack::Es9), Verdict::Ok, "{ok}");
        }
        for bad in [
            "\\b",
            "\\n",
            "(a|)",
            "a|",
            "(ab",
            "a)b",
            "[ab",
            "[z-a]",
            "a{2,1}",
            "a{,3}",
            "a{3",
            "x\"y",
            "\\s-\\s*<",
            "<abc>",
            "<a-b>",
            "a~",
            "a&",
            "\\",
            "[a-]",
        ] {
            assert!(invalid(bad), "{bad}");
        }
    }

    #[test]
    fn lucene_9_and_10_read_escaped_ranges_differently() {
        assert!(matches!(
            check("[\\.-z-]x", Stack::Es9),
            Verdict::Invalid { .. }
        ));
        assert_eq!(check("[\\.-z-]x", Stack::Es8), Verdict::Ok);
        assert_eq!(check("[\\~-!]x", Stack::Es9), Verdict::Ok);
        assert!(matches!(
            check("[\\~-!]x", Stack::Es8),
            Verdict::Invalid { .. }
        ));
        // Lucene 9's recursive finiteness check stops at 1000 levels.
        assert_eq!(check(".{1,1500}", Stack::Es8), Verdict::TooLarge);
        assert_eq!(check(".{1,1500}", Stack::Es9), Verdict::Ok);
        assert_eq!(check("(abc){3000}", Stack::Es8), Verdict::Ok);
    }

    #[test]
    fn collapse_matches_elasticsearch() {
        assert_eq!(collapse_quantifiers("a+?b**c?+"), "a*b*c*");
        assert_eq!(collapse_quantifiers("[+*]\"**\"a\\++"), "[+*]\"**\"a\\++");
    }

    /// Every order of `items`.
    fn permutations(items: &[Point]) -> Vec<Vec<Point>> {
        if items.len() <= 1 {
            return vec![items.to_vec()];
        }
        let mut all = Vec::new();
        for (i, first) in items.iter().enumerate() {
            let mut rest = items.to_vec();
            rest.remove(i);
            for mut tail in permutations(&rest) {
                tail.insert(0, *first);
                all.push(tail);
            }
        }
        all
    }

    #[test]
    fn the_points_of_one_code_point_apply_alike_in_any_order() {
        // #3351: `sort_points` orders by code point alone, so the points of one
        // code point reach `apply` in any order. Destinations 0, 1 and 3 are
        // open (1 and 3 twice) from code point 5; at 9, 0 closes and opens
        // again, 1 closes once, 3 closes twice (2 to 0), 2 opens: every order
        // leaves the same counts and open set.
        let opened = [(5, 0, 1), (5, 1, 1), (5, 1, 1), (5, 3, 1), (5, 3, 1)];
        let at_nine = [
            (9, 0, -1),
            (9, 0, 1),
            (9, 1, -1),
            (9, 2, 1),
            (9, 3, -1),
            (9, 3, -1),
        ];
        for order in permutations(&at_nine) {
            let points: Vec<Point> = opened.iter().copied().chain(order).collect();
            let (mut counts, mut open) = (vec![0u32; 4], Vec::new());
            let next = apply(&points, 0, &mut counts, &mut open);
            assert_eq!(next, opened.len());
            assert_eq!(apply(&points, next, &mut counts, &mut open), points.len());
            assert_eq!(
                (counts, open),
                (vec![1, 1, 1, 0], vec![0, 1, 2]),
                "{points:?}"
            );
        }
    }

    #[test]
    fn an_intersection_of_any_strings_keeps_its_verdict_and_its_work() {
        // #3351: the nightly's 2 s timeout on `query_at`. Sorting the end points
        // by code point alone made this check about 2.3 times faster; the
        // verdicts and the work counted were what they were. (8.19's work was
        // 39,540 before its minimization moved to Hopcroft's refinement: #3487.)
        // #3952: 9.x's two readings cost 6,451,580 units, TooComplex; the
        // collapsed one is 1,783,978, TooComplex, under the budget of 3,000,000
        // (so it is built to its end), and the literal one stops
        // at the budget and 53,016 units of the step that crosses it: not checked.
        let body = "(@i).ai+++++++*********.......+&i@@@@@.:********+&i@@K@@.:*";
        assert_eq!(
            check_counted(body, Stack::Es9),
            (Verdict::Unchecked, 1_783_978 + 3_000_000 + 53_016)
        );
        assert_eq!(check_counted(body, Stack::Es8), (Verdict::Ok, 20_031));
    }

    /// The coarsest partition of the states of a total automaton (`accept`, and
    /// `table[s][c]` the state `s` leads to on point `c`) that respects
    /// acceptance and the transitions, by Moore's rounds, numbered in the order
    /// of each block's first state: what `refine` gave before #3487.
    fn moore(accept: &[bool], table: &[Vec<usize>]) -> Vec<usize> {
        let mut block: Vec<usize> = accept.iter().map(|&a| usize::from(a)).collect();
        loop {
            let mut ids: std::collections::HashMap<(usize, Vec<usize>), usize> =
                std::collections::HashMap::new();
            let next: Vec<usize> = (0..accept.len())
                .map(|s| {
                    let key = (block[s], table[s].iter().map(|&d| block[d]).collect());
                    let len = ids.len();
                    *ids.entry(key).or_insert(len)
                })
                .collect();
            let stable = next.iter().max() == block.iter().max()
                && (0..accept.len())
                    .all(|s| (0..s).all(|u| (block[s] == block[u]) == (next[s] == next[u])));
            block = next;
            if stable {
                return block;
            }
        }
    }

    /// `refine` on the total automaton `accept`, `table`.
    fn hopcroft(accept: &[bool], table: &[Vec<usize>], width: usize) -> Option<Vec<usize>> {
        let t = Automaton {
            accept: accept.to_vec(),
            trans: vec![Vec::new(); accept.len()],
        };
        refine(&t, table, width, &mut 0)
    }

    #[test]
    fn refinement_is_the_coarsest_partition_numbered_by_first_state() {
        // Random total automata of up to 40 states on up to 5 points, and
        // chains (a long literal), cycles and all-accepting ones among them.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut draw = |below: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            usize::try_from(state % below as u64).unwrap_or(0)
        };
        for round in 0..2000 {
            let n = 1 + draw(40);
            let width = 1 + draw(5);
            let accept: Vec<bool> = (0..n).map(|_| draw(3) == 0).collect();
            let table: Vec<Vec<usize>> = (0..n)
                .map(|s| {
                    (0..width)
                        .map(|c| match round % 4 {
                            // A chain into a dead last state.
                            0 if c == 0 => (s + 1).min(n - 1),
                            0 => n - 1,
                            // A cycle.
                            1 => (s + 1 + c) % n,
                            _ => draw(n),
                        })
                        .collect()
                })
                .collect();
            assert_eq!(
                hopcroft(&accept, &table, width),
                Some(moore(&accept, &table)),
                "{accept:?} {table:?}"
            );
        }
    }

    #[test]
    fn a_chain_is_split_one_state_at_a_time_in_less_than_quadratic_work() {
        // #3487: a chain of n states with one accepting end, the automaton of
        // a long literal, needs n - 1 of Moore's rounds of n · (width + 1)
        // units each: 40 million units at 2,000 states on 10 points, past
        // `WORK_BUDGET`. Hopcroft's refinement splits it within about
        // `width · n log n`.
        let (n, width) = (2000, 10);
        let accept: Vec<bool> = (0..n).map(|s| s == n - 2).collect();
        let table: Vec<Vec<usize>> = (0..n)
            .map(|s| {
                (0..width)
                    .map(|c| if c == 0 { (s + 1).min(n - 1) } else { n - 1 })
                    .collect()
            })
            .collect();
        let t = Automaton {
            accept: accept.clone(),
            trans: vec![Vec::new(); n],
        };
        let mut work = 0;
        let block = refine(&t, &table, width, &mut work);
        assert_eq!(block, Some((0..n).collect::<Vec<_>>()));
        assert!(work < 1_000_000, "{work}");
    }

    #[test]
    fn nested_repetitions_stop_within_twice_the_budget() {
        // #4869: 9.x's `{min,max}` copied a large automaton to the last of its
        // repetitions, whatever that cost: 20 million units, and past the fuzz
        // target's 2 s of CPU time. Other nests took 366 million.
        let (verdict, work) = check_counted("(((~(x)){4,27}){2,72}){3,35}", Stack::Es9);
        assert_eq!(verdict, Verdict::Unchecked);
        assert!(work <= 2 * WORK_BUDGET, "{work}");
        // The same for each nest of three repetitions of a few bodies.
        let repeats = ["*", "{40,}", "{4,27}", "{0,90}"];
        for body in ["x", "~(x)"] {
            for first in repeats {
                for second in repeats {
                    for third in repeats {
                        let regexp = format!("((({body}){first}){second}){third}");
                        for stack in [Stack::Es8, Stack::Es9] {
                            let (_, work) = check_counted(&regexp, stack);
                            assert!(work <= 2 * WORK_BUDGET, "{regexp} {stack:?}: {work}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_repetition_of_the_most_states_keeps_its_verdict() {
        // `MAX_STATES` holds once the dead states are gone: 200,001 states here
        // before that, an initial one for each of the 100,000 copies.
        for body in ["x{0,100000}x", "a(xyz){0,50000}x", "x{0,99999}x"] {
            assert_eq!(check(body, Stack::Es9), Verdict::TooComplex, "{body}");
        }
    }

    #[test]
    fn a_copy_with_many_accepting_states_and_ranges_stops_at_the_budget() {
        // The states that accept times the ranges the next copy starts with, in
        // one copy: 242 million units.
        let class: String = (0..1000u32)
            .filter_map(|i| char::from_u32(0x4e00 + 2 * i))
            .collect();
        let (verdict, work) =
            check_counted(&format!("([{class}]|y{{0,60000}}){{0,2}}"), Stack::Es9);
        assert_eq!(verdict, Verdict::Unchecked);
        assert!(work <= 2 * WORK_BUDGET, "{work}");
    }

    /// #5467: `{n}` of the empty string is `n` automata that add nothing to a
    /// follow set, and `link` walked all the later ones from each, `n * n / 2`
    /// steps that no work counts: seconds at the fuzzer's `{28332}`, minutes
    /// at the most copies built. A clock, as there is no work to hold to a
    /// bound: the check takes milliseconds.
    #[test]
    fn repeating_the_empty_string_the_most_times_is_not_quadratic() {
        let started = std::time::Instant::now();
        for body in ["(((()){0}){199999})", "(a(((()){0}){20000})b)"] {
            for stack in [Stack::Es9, Stack::Es8] {
                assert_eq!(check(body, stack), Verdict::Ok, "{body}");
            }
        }
        assert!(started.elapsed().as_secs() < 30, "{:?}", started.elapsed());
    }

    #[test]
    fn a_long_body_is_checked_in_work_linear_in_its_length() {
        // #3487: a JSON line read as one `/.../` body, a concatenation of
        // hundreds of characters, groups and quoted strings, took 8.19's
        // minimization past the work budget (8 million units, 50 to 100 ms) by
        // Moore's rounds; four of them in a query took the lucene fuzz target
        // past a second.
        let body = [
            r#"checkpoint_harmony_email_and_collaboration_overview.json"}"#,
            r#"{"query": "(-@event.security_event.security_event_action.action_type:* OR @event.security_event.security_event_action.action_type:(send_email_to* OR phishing_found_event) OR @event.security_event.entity_payload.current_state:(detected OR Detected)) -@event.security_event.security_event_action.action_type:(block_user OR auto_restore OR quarantine_email OR quarantine_file OR move_to_spam OR inline_attachment_change OR add_spam_header OR add_graymail_header OR add_smart_banner OR subject_body_change_set)", "context": "other", "licence": "BSD-3-Clause", "source": "https:"#,
        ]
        .join("\n");
        let (verdict, work) = check_counted(&body, Stack::Es8);
        assert_eq!(verdict, Verdict::Ok);
        assert!(work < 1_000_000, "{work}");
    }

    /// The automaton of a state for each of `accept` (whether it accepts),
    /// with the transitions `(from, min, max, to)`.
    fn automaton(accept: &[bool], edges: &[(usize, u32, u32, usize)]) -> Automaton {
        let mut trans = vec![Vec::new(); accept.len()];
        for &(from, min, max, to) in edges {
            trans[from].push((min, max, to));
        }
        Automaton {
            accept: accept.to_vec(),
            trans,
        }
    }

    #[test]
    fn the_live_states_are_those_reached_that_reach_an_accepting_one() {
        // 0 -a-> 1 (accepting) -b-> 2 (reaches nothing), 0 -c-> 2, and 3, which
        // nothing reaches, -d-> 1.
        let a = automaton(
            &[false, true, false, false],
            &[
                (0, 97, 97, 1),
                (1, 98, 98, 2),
                (0, 99, 99, 2),
                (3, 100, 100, 1),
            ],
        );
        assert_eq!(live_states(&a), Some(vec![true, true, false, false]));
        // Every state live: nothing to remove.
        let all = automaton(&[false, true], &[(0, 97, 97, 1), (1, 98, 98, 0)]);
        assert_eq!(live_states(&all), None);
        // States 0 and 1, and the one transition between them, `a`: two
        // states, and the transition added and counted by `finish`.
        let live = vec![true, true, false, false];
        assert_eq!(keep_live_cost(&a, &live), 4);
        let mut work = 0;
        let kept = keep_live(a, live, &mut work);
        assert_eq!(work, 4);
        assert_eq!(kept.accept, [false, true]);
        assert_eq!(kept.trans, [vec![(97, 97, 1)], vec![]]);
    }

    #[test]
    fn keep_live_costs_what_it_spends() {
        // #3797: the intersection stops before removing its dead states when
        // `keep_live_cost` says they would take it past `WORK_BUDGET`; the
        // verdict is the same only if the cost is what `keep_live` spends.
        // Random automata of up to 30 states with up to 4 transitions each.
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut draw = |below: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            usize::try_from(state % below as u64).unwrap_or(0)
        };
        let mut removed = 0;
        for _ in 0..2000 {
            let n = 1 + draw(30);
            let accept: Vec<bool> = (0..n).map(|_| draw(4) == 0).collect();
            let mut edges = Vec::new();
            for from in 0..n {
                for _ in 0..draw(5) {
                    let min = u32::try_from(draw(200)).unwrap_or(0);
                    edges.push((from, min, min + 1, draw(n)));
                }
            }
            let a = automaton(&accept, &edges);
            let Some(live) = live_states(&a) else {
                continue;
            };
            removed += 1;
            let cost = keep_live_cost(&a, &live);
            let mut work = 0;
            let kept = keep_live(a, live.clone(), &mut work);
            assert_eq!(cost, work, "{accept:?} {edges:?}");
            assert_eq!(kept.len(), live.iter().filter(|&&l| l).count());
        }
        // Most draws have a dead state: the check is not vacuous.
        assert!(removed > 1000, "{removed}");
    }

    #[test]
    fn determinization_effort() {
        let copy =
            "(Copy-Item|cpi) .{2,128} -Destination .{1,32}\\\\Windows\\\\(System32|SysWOW64)";
        for stack in [Stack::Es8, Stack::Es9] {
            assert_eq!(check(copy, stack), Verdict::TooComplex);
            assert_eq!(check(".{2,128}x", stack), Verdict::Ok);
            assert_eq!(check("[a-z]+@[a-z]+\\.com", stack), Verdict::Ok);
        }
        // Lucene 9 refuses a repeat whose expansion would exceed the limit
        // up front; Lucene 10 builds the (deterministic) chain.
        assert_eq!(check("(abc){1,5000}", Stack::Es8), Verdict::TooComplex);
        assert_eq!(check("(abc){1,5000}", Stack::Es9), Verdict::Ok);
    }

    /// The automaton answers for a regexp nested [`MAX_DEPTH`] levels and for
    /// none deeper.
    #[test]
    fn a_regexp_too_deep_to_check_has_no_answer() {
        let nested = |levels: usize| format!("{}a", "~".repeat(levels));
        // An even run of complements is `a` again.
        assert_eq!(the_one_text(&nested(MAX_DEPTH)).as_deref(), Some("a"));
        assert_eq!(matches_everything(&nested(MAX_DEPTH + 1)), None);
    }
}
