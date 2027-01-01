//! Regular expressions: a pattern and its flags as a module writes them, and the
//! test of a value by one.
//!
//! What is proved: an expression is read exactly when its flags are LogScale's and
//! it refers back to no named group, its pattern is then `meaning`'s
//! `read_pattern`, and the test holds of a value that is one string where
//! `meaning`'s `found` says so. The named groups are those that `meaning` counts, also
//! of an expression that is not read.

use opentide_cql::reading;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, conversion, converted, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, are_flags, read_pattern as read_pattern_of, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, open_json, says};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, tells, true_when, worth};
use crate::words::{As, Case, Dialect, Span, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

use super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::compared::lemma_any_passes;
#[cfg(verus_keep_ghost)]
use super::compared::lemma_one_passes;
#[cfg(verus_keep_ghost)]
use super::meaning::captures::{groups_named, numbered};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, LONGEST, all_flags, behind, closing, found, known_flags, module_flags,
    name_length, open_name, plain_groups, quote_ends, read_pattern, starts_insensitive,
};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::read::branches::may_name_a_group as may_name_a_group_said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{listed, one};

/// A regular expression as the module writes it.
#[verus_verify]
pub(super) struct Regexp {
    /// With its named groups as plain ones.
    pub pattern: String,
    pub insensitive: bool,
    pub flags: &'static str,
    /// The named groups, by their numbers.
    pub groups: Vec<(String, u32)>,
}

/// Reads a pattern and its flags; `None` for one with a flag that LogScale has not,
/// for one that refers back to a named group, which plain groups cannot say, for one
/// that is too long, and for one with a `(?P<name>`, which LogScale does not read.
#[verus_spec(r =>
    ensures
        r is Some <==> known_flags(flags@) && read_pattern(source@) is Some,
        r matches Some(re) ==> reads(re, source@, flags@),
)]
pub(super) fn regexp(source: &str, flags: &str) -> Option<Regexp> {
    let written = characters(flags);
    let (mut insensitive, mut lines, mut dot) = (false, false, false);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            written@ == flags@,
            i <= written@.len(),
            known_flags(flags@.take(i as int)),
            insensitive == flags@.take(i as int).contains('i'),
            lines == flags@.take(i as int).contains('m'),
            dot == flags@.take(i as int).contains('d'),
        decreases written@.len() - i
    ))]
    while i < written.len() {
        let c = written[i];
        proof! {
            assert(flags@.take(i + 1) =~= flags@.take(i as int).push(c));
            lemma_push_contains(flags@.take(i as int), c, 'i');
            lemma_push_contains(flags@.take(i as int), c, 'm');
            lemma_push_contains(flags@.take(i as int), c, 'd');
        }
        if c == 'i' {
            insensitive = true;
        } else if c == 'm' {
            lines = true;
        } else if c == 'd' {
            dot = true;
        } else if c != 'g' && c != 'F' {
            proof! { assert(flags@[i as int] == c); }
            return None;
        }
        i += 1;
    }
    proof! { assert(flags@.take(i as int) =~= flags@); }
    let all = characters(source);
    if all.len() > u32::MAX as usize {
        return None;
    }
    let from = after_insensitive(all.as_slice());
    let inline = from > 0;
    proof! { assert(all@.skip(0) =~= all@); }
    let (pattern, groups) = named_groups(all.as_slice(), from);
    let pattern = pattern?;
    let module = match (lines, dot) {
        (true, true) => "ms",
        (true, false) => "m",
        (false, true) => "s",
        (false, false) => "",
    };
    proof! {
        reveal_strlit("ms");
        reveal_strlit("m");
        reveal_strlit("s");
        reveal_strlit("");
        if lines && dot {
            assert(module@ =~= seq!['m', 's']);
            assert(module_flags(flags@) =~= seq!['s', 'm']);
            lemma_flag_order();
        } else {
            assert(module@ =~= module_flags(flags@));
        }
        assert(same_flags(module@, module_flags(flags@)));
        lemma_push_contains(flags@, 'i', 'i');
    }
    Some(Regexp {
        pattern,
        insensitive: inline || insensitive,
        flags: module,
        groups,
    })
}

/// Whether a `>` that may close a name stands at a place or after it, and where.
#[verus_spec(r =>
    requires
        start <= from <= s@.len(),
    ensures
        match r {
            Some(at) => from <= at < s@.len()
                && closing(s@.skip(start as int), (from - start) as nat) == Some((at - start) as nat),
            None => closing(s@.skip(start as int), (from - start) as nat) is None,
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        unused_variables,
        reason = "the proof speaks of what follows the start"
    )
)]
fn closed_at(s: &[char], start: usize, from: usize) -> Option<usize> {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= from <= at <= s@.len(),
            closing(s@.skip(start as int), (from - start) as nat)
                == closing(s@.skip(start as int), (at - start) as nat),
        decreases s@.len() - at
    ))]
    while at < s.len() {
        if s[at] == '>' {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Whether a regular expression may name a group: a `(` is followed by `?<name>`, which is
/// no look behind. A `\(` counts too, so that this says so of more patterns than name one.
#[verus_spec(r =>
    ensures
        r == may_name_a_group_said(pattern@),
)]
pub(super) fn may_name_a_group(pattern: &str) -> bool {
    let chars = characters(pattern);
    let all = chars.as_slice();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            all@ == pattern@,
            forall|i: int| 0 <= i < at ==> !(pattern@[i] == '(' && name_length(#[trigger] pattern@.skip(i + 1)) is Some),
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        if all[at] == '(' && name_at(all, at + 1).is_some() {
            return true;
        }
        at += 1;
    }
    false
}

/// Where the name of a group begins and where its `>` stands, when what follows a
/// `(` names one.
#[verus_spec(r =>
    requires
        start <= s@.len(),
    ensures
        match r {
            Some((head, at)) => head == start + 2 && head <= at < s@.len()
                && name_length(s@.skip(start as int)) == Some((at + 1 - start) as nat),
            None => name_length(s@.skip(start as int)) is None,
        },
)]
pub(super) fn name_at(s: &[char], start: usize) -> Option<(usize, usize)> {
    let left = s.len() - start;
    if !(left >= 2 && s[start] == '?' && s[start + 1] == '<')
        || (left > 2 && (s[start + 2] == '=' || s[start + 2] == '!'))
    {
        return None;
    }
    let at = closed_at(s, start, start + 2)?;
    Some((start + 2, at))
}

/// The characters of a slice from one place to another, as a text.
#[verus_spec(r =>
    requires
        from <= to <= s@.len(),
    ensures
        r@ == s@.subrange(from as int, to as int),
)]
pub(super) fn text_of(s: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= s@.len(),
            out@ == s@.subrange(from as int, i as int),
        decreases to - i
    ))]
    while i < to {
        out.push(s[i]);
        proof! { assert(s@.subrange(from as int, i + 1) =~= s@.subrange(from as int, i as int).push(s@[i as int])); }
        i += 1;
    }
    out
}

/// Where the quotation ends that a `\Q` at this place begins.
#[verus_spec(r =>
    requires
        start + 1 < s@.len(),
    ensures
        start + 2 <= r <= s@.len(),
        r - start == quote_ends(s@.skip(start as int), 2),
)]
fn quoted_to(s: &[char], start: usize) -> usize {
    let mut at = start + 2;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start + 2 <= at <= s@.len(),
            quote_ends(s@.skip(start as int), 2)
                == quote_ends(s@.skip(start as int), (at - start) as nat),
        decreases s@.len() - at
    ))]
    while at < s.len() && s.len() - at > 1 {
        if s[at] == '\\' && s[at + 1] == 'E' {
            return at + 2;
        }
        at += 1;
    }
    s.len()
}

/// What a `\` begins, written as it is: where it ends, and whether it is one that is read.
#[verus_spec(r =>
    requires
        i < s@.len(),
        s@[i as int] == '\\',
    ensures
        i < r.0 <= s@.len(),
        r.1 ==> behind(old(out)@, plain_groups(s@.skip(i as int), classes as nat))
            == behind(final(out)@, plain_groups(s@.skip(r.0 as int), classes as nat)),
        !r.1 ==> plain_groups(s@.skip(i as int), classes as nat) is None,
        forall|n: nat| #[trigger] numbered(s@.skip(i as int), classes as nat, n)
            == numbered(s@.skip(r.0 as int), classes as nat, n),
)]
fn escaped(s: &[char], i: usize, classes: usize, out: &mut String) -> (usize, bool) {
    proof_decl! { let ghost (was, now, deep) = (out@, s@.skip(i as int), classes as nat); }
    proof! { assert(now[0] == '\\'); }
    if s.len() - i == 1 {
        out.push('\\');
        proof! {
            assert(now =~= seq!['\\']);
            assert(out@ =~= was + now);
            assert(s@.skip(i + 1) =~= Seq::empty());
            assert(out@ + Seq::<char>::empty() =~= out@);
        }
        return (i + 1, true);
    }
    let next = s[i + 1];
    proof! { assert(now[1] == next); }
    if next == 'Q' {
        let end = quoted_to(s, i);
        let quoted = text_of(s, i, end);
        out.push_str(quoted.as_str());
        proof! {
            let n = end - i;
            assert(quoted@ =~= now.take(n));
            assert(now.skip(n) =~= s@.skip(end as int));
            assert(out@ =~= was + now.take(n));
            lemma_behind(was, now.take(n), plain_groups(now.skip(n), deep));
        }
        return (end, true);
    }
    out.push('\\');
    out.push(next);
    proof! {
        assert(now.skip(2) =~= s@.skip(i + 2));
        assert(out@ =~= was + now.take(2));
        lemma_behind(was, now.take(2), plain_groups(now.skip(2), deep));
    }
    (i + 2, !(next == 'k' && classes == 0))
}

/// The pattern from a place on with `(?<name>` written `(`, where it is one that is
/// read, and the number of each name.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        match r.0 {
            Some(pattern) => plain_groups(s@.skip(from as int), 0) == Some(pattern@),
            None => plain_groups(s@.skip(from as int), 0) is None,
        },
        names_fit(r.1@, numbered(s@.skip(from as int), 0, 0), s@.len() <= LONGEST),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn named_groups(s: &[char], from: usize) -> (Option<String>, Vec<(String, u32)>) {
    let mut out = String::new();
    let mut groups = Vec::new();
    let mut read = true;
    let mut count = 0_u32;
    let mut classes = 0_usize;
    let mut i = from;
    proof_decl! {
        let ghost whole = s@.skip(from as int);
        let ghost mut had: Seq<(Text, nat)> = Seq::empty();
        let ghost mut n: nat = 0;
    }
    proof! {
        assert forall|t: Text| #[trigger] behind(Seq::empty(), Some(t)) == Some(t) by {
            assert(Seq::<char>::empty() + t =~= t);
        }
        assert(had + numbered(whole, 0, 0) =~= numbered(whole, 0, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s@.len(),
            classes <= i,
            whole == s@.skip(from as int),
            plain_groups(whole, 0) == if read {
                behind(out@, plain_groups(s@.skip(i as int), classes as nat))
            } else {
                None
            },
            n <= i,
            s@.len() <= LONGEST ==> count == n,
            names_fit(groups@, had, s@.len() <= LONGEST),
            numbered(whole, 0, 0) == had + numbered(s@.skip(i as int), classes as nat, n),
        decreases s@.len() - i
    ))]
    while i < s.len() {
        let c = s[i];
        proof_decl! { let ghost (was, now, deep) = (out@, s@.skip(i as int), classes as nat); }
        proof! {
            assert(now[0] == c);
            assert(now.skip(1) =~= s@.skip(i + 1));
        }
        if c == '\\' {
            let (to, known) = escaped(s, i, classes, &mut out);
            if !known {
                read = false;
            }
            i = to;
        } else {
            out.push(c);
            let mut after = i + 1;
            if c == '[' {
                classes += 1;
            } else if c == ']' {
                classes = classes.saturating_sub(1);
            } else if c == '(' && classes == 0 {
                if s.len() - i > 3 && s[i + 1] == '?' && s[i + 2] == 'P' && s[i + 3] == '<' {
                    read = false;
                }
                if let Some((head, at)) = name_at(s, i + 1) {
                    count = count.saturating_add(1);
                    let name = text_of(s, head, at);
                    proof! {
                        let one = (name@, n + 1);
                        let rest = now.skip(1);
                        assert(name@ =~= rest.subrange(2, at - i - 1));
                        assert(rest.skip(at - i) =~= s@.skip(at + 1));
                        let more = numbered(s@.skip(at + 1), 0, n + 1);
                        assert(numbered(now, 0, n) == seq![one] + more);
                        assert(had + (seq![one] + more) =~= had.push(one) + more);
                        had = had.push(one);
                        n = n + 1;
                    }
                    groups.push((name, count));
                    after = at + 1;
                } else if !(i + 1 < s.len() && s[i + 1] == '?') {
                    count = count.saturating_add(1);
                    proof! { n = n + 1; }
                }
            }
            proof! {
                assert(now.skip(1).skip(after - (i + 1)) =~= s@.skip(after as int));
                assert(out@ =~= was + seq![c]);
                lemma_behind(was, seq![c], plain_groups(s@.skip(after as int), classes as nat));
            }
            i = after;
        }
    }
    proof! {
        assert(s@.skip(i as int) =~= Seq::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
        assert(had + Seq::<(Text, nat)>::empty() =~= had);
    }
    (if read { Some(out) } else { None }, groups)
}

/// The names of the groups of an expression as the query writes it, also of one that is
/// not read.
#[verus_spec(r =>
    ensures
        r@.len() == groups_named(source@).len(),
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@ == groups_named(source@)[i].0,
)]
pub(super) fn group_names(source: &str) -> Vec<String> {
    let all = characters(source);
    let from = after_insensitive(all.as_slice());
    let (_, groups) = named_groups(all.as_slice(), from);
    proof! { assert(all@.skip(0) =~= all@); }
    let mut names: Vec<String> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == groups@,
            names@.len() == it.index@,
            forall|i: int| 0 <= i < names@.len() ==> (#[trigger] names@[i])@ == groups@[i].0@,
    ))]
    for (name, _) in groups {
        names.push(name);
    }
    names
}

/// How long the `(?i)` is that an expression begins with.
#[verus_spec(r =>
    ensures
        r == if starts_insensitive(all@) { 4int } else { 0 },
        r <= all@.len(),
)]
pub(super) fn after_insensitive(all: &[char]) -> usize {
    if all.len() >= 4 && all[0] == '(' && all[1] == '?' && all[2] == 'i' && all[3] == ')' {
        4
    } else {
        0
    }
}

/// The pattern and flags of a regex literal.
#[verus_spec(r =>
    ensures
        r is Some <==> known_flags(of.flags@) && read_pattern(of.pattern@) is Some,
        r matches Some(re) ==> reads(re, of.pattern@, of.flags@),
)]
pub(super) fn literal_regexp(of: &reading::Regex) -> Option<Regexp> {
    regexp(&of.pattern, &of.flags)
}

#[verus_verify]
impl Lowerer<'_> {
    /// Whether ignoring case folds A to Z or all of Unicode.
    #[verus_spec(r =>
        ensures
            !insensitive ==> r.formal() == Case::Exact.formal(),
            insensitive ==> open_case(open_name(unknown@), r),
    )]
    pub(super) fn case(&self, insensitive: bool, unknown: &str) -> Choice<Case> {
        if insensitive {
            let why = self.unknown(unknown);
            let r = Choice::open(&why, Case::Ascii, Case::Simple);
            proof! { assert(two_cases(why) == r.formal()); }
            r
        } else {
            Choice::of(Case::Exact)
        }
    }

    /// A test of a value by a regular expression, anywhere in it; a negated one
    /// takes a value that is not there.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value, pattern: Text, flags: Text|
                #![trigger q.env, worth(w, of, s, v), found(q, v, pattern, flags)]
                q.env == w.env && worth(w, of, s, v) && one_string(v) && reads(*re, pattern, flags) ==>
                    true_when(w, r, s, found(q, v, pattern, flags) != negated),
            forall|q: Asked, w: World, s: Scope, v: Value, pattern: Text, flags: Text|
                #![trigger q.env, worth(w, of, s, v), found_in(q, v, pattern, flags)]
                q.env == w.env && worth(w, of, s, v) && !negated && reads(*re, pattern, flags) ==>
                    true_when(w, r, s, found_in(q, v, pattern, flags)),
    )]
    pub(super) fn regex_test(&self, of: Term, re: &Regexp, negated: bool) -> Predicate {
        let written = Term::text(&re.pattern);
        proof_decl! { let ghost first = written; }
        let how = How {
            all: false,
            every: None,
            converted: Some(As::Str),
            negated,
            missing: if negated { Truth::True } else { Truth::False },
        };
        let case = self.case(re.insensitive, "regex_case");
        proof_decl! { let ghost (tested_term, letters) = (of, case); }
        let op = Op::Regex(case, Dialect::Java, re.flags, Span::Part);
        let values = vec![written];
        proof_decl! { let ghost all = values@; }
        let r = tested(of, op, values, how);
        proof! {
            assert(all =~= seq![first]);
            assert forall|q: Asked, w: World, s: Scope, v: Value, pattern: Text, flags: Text|
                #![trigger q.env, worth(w, tested_term, s, v), found(q, v, pattern, flags)]
                q.env == w.env && worth(w, tested_term, s, v) && one_string(v) && reads(*re, pattern, flags) implies
                    true_when(w, r, s, found(q, v, pattern, flags) != negated) by {
                lemma_text_worth(w, first, s, re.pattern@);
                let u = Value::Str(re.pattern@);
                let values = seq![u];
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, found(q, v, pattern, flags) != negated) by {
                    let t = p->Test_0;
                    Case::Exact.lemma_reads();
                    Dialect::Java.lemma_reads();
                    Span::Part.lemma_reads();
                    assert(op_says(op, t.op));
                    assert(case_says(op, t.case));
                    if re.insensitive {
                        let why = choose|why: Unknown| why.name() == open_name("regex_case"@) && #[trigger] two_cases(why) == letters.formal();
                        lemma_open_option(why, Case::Ascii, Case::Simple, t.case);
                    }
                    assert forall|i: int| 0 <= i < all.len() implies worth(w, #[trigger] all[i], s, values[i]) by {}
                    lemma_made_so_tells(w, p, tested_term, op, all, how, s, v, values);
                    let case = opentide_semantics::env::taken(w.env, t.case);
                    lemma_one_passes(w.env, w.module.tokenizers, t.op, case, how, v, u);
                    lemma_regex_compare(w.env, w.module.tokenizers, t.op, case, v, re.pattern@);
                }
            }
        }
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value, pattern: Text, flags: Text|
                #![trigger q.env, worth(w, tested_term, s, v), found_in(q, v, pattern, flags)]
                q.env == w.env && worth(w, tested_term, s, v) && !negated && reads(*re, pattern, flags) implies
                    true_when(w, r, s, found_in(q, v, pattern, flags)) by {
                lemma_text_worth(w, first, s, re.pattern@);
                let u = Value::Str(re.pattern@);
                let values = seq![u];
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, found_in(q, v, pattern, flags)) by {
                    let t = p->Test_0;
                    Case::Exact.lemma_reads();
                    Dialect::Java.lemma_reads();
                    Span::Part.lemma_reads();
                    assert(op_says(op, t.op));
                    assert(case_says(op, t.case));
                    if re.insensitive {
                        let why = choose|why: Unknown| why.name() == open_name("regex_case"@) && #[trigger] two_cases(why) == letters.formal();
                        lemma_open_option(why, Case::Ascii, Case::Simple, t.case);
                    }
                    assert forall|i: int| 0 <= i < all.len() implies worth(w, #[trigger] all[i], s, values[i]) by {}
                    lemma_made_so_tells(w, p, tested_term, op, all, how, s, v, values);
                    let case = opentide_semantics::env::taken(w.env, t.case);
                    lemma_any_passes(w.env, w.module.tokenizers, t.op, case, v, re.pattern@);
                    let of = opentide_semantics::value::listed(opentide_semantics::value::one(v));
                    assert forall|i: int| 0 <= i < of.len() implies (compare(w.env, w.module.tokenizers, asking(t.op, case, Some(As::Str)), #[trigger] of[i], u) is True) == found(q, of[i], pattern, flags) by {
                        lemma_regex_compare(w.env, w.module.tokenizers, t.op, case, of[i], re.pattern@);
                    }
                }
            }
        }
        r
    }
}

verus! {

/// The two ways of ignoring case, of which the environment takes one.
pub(super) open spec fn two_cases(why: Unknown) -> formal::Json {
    open_json(why, formal::Json::List(seq![Case::Ascii.formal(), Case::Simple.formal()]))
}

/// Whether a letter case is one of the two, under this name.
pub(super) open spec fn open_case(name: Text, of: Choice<Case>) -> bool {
    exists|why: Unknown| why.name() == name && #[trigger] two_cases(why) == of.formal()
}

/// Whether an expression is the one that a pattern and its flags are read as.
pub(super) open spec fn reads(re: Regexp, pattern: Text, flags: Text) -> bool {
    &&& read_pattern(pattern) == Some(re.pattern@)
    &&& same_flags(re.flags@, module_flags(flags))
    &&& forall|i: int|
        0 <= i < re.flags@.len() ==> (#[trigger] re.flags@[i] == 's' || re.flags@[i] == 'm')
    &&& re.insensitive == all_flags(pattern, flags).contains('i')
    &&& names_fit(re.groups@, groups_named(pattern), true)
}

/// Whether groups are these by name, and by number where they are `counted`.
pub(super) open spec fn names_fit(
    of: Seq<(String, u32)>,
    to: Seq<(Text, nat)>,
    counted: bool,
) -> bool {
    &&& of.len() == to.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).0@ == to[i].0 && (counted ==> of[i].1 == to[i].1)
}

/// Whether an expression finds something in an element of a value.
pub(super) open spec fn found_in(q: Asked, v: Value, pattern: Text, flags: Text) -> bool {
    exists|i: int|
        0 <= i < listed(one(v)).len() && found(q, #[trigger] listed(one(v))[i], pattern, flags)
}

/// Whether two writings of flags search alike.
pub(super) open spec fn same_flags(a: Text, b: Text) -> bool {
    forall|p: Text, case: Case, asks: Asks, s: Text| #[trigger]
        regex_matches(Dialect::Java, p, a, case, asks, s) == regex_matches(
            Dialect::Java,
            p,
            b,
            case,
            asks,
            s,
        )
}

/// The order in which `m` and `s` are written says nothing.
proof fn lemma_flag_order()
    ensures
        same_flags(seq!['m', 's'], seq!['s', 'm']),
{
    let (a, b) = (seq!['m', 's'], seq!['s', 'm']);
    assert forall|c: char| a.contains(c) == b.contains(c) by {
        assert(a[0] == b[1] && a[1] == b[0]);
        if a.contains(c) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == c;
            assert(b[1 - i] == c);
        }
        if b.contains(c) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == c;
            assert(a[1 - i] == c);
        }
    }
    assert(are_flags(Dialect::Java, a) == are_flags(Dialect::Java, b)) by {
        if are_flags(Dialect::Java, a) {
            assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == a[1 - i] by {}
            assert(a[0] == b[1] && a[1] == b[0]);
        }
        if are_flags(Dialect::Java, b) {
            assert(a[0] == b[1] && a[1] == b[0]);
        }
    }
    assert forall|p: Text, case: Case, asks: Asks, s: Text| #[trigger]
        regex_matches(Dialect::Java, p, a, case, asks, s) == regex_matches(
            Dialect::Java,
            p,
            b,
            case,
            asks,
            s,
        ) by {
        reveal(regex_matches);
        reveal(read_pattern_of);
        assert(a.contains('s') == b.contains('s'));
        assert(a.contains('m') == b.contains('m'));
        assert(a.contains('x') == b.contains('x'));
        assert(read_pattern_of(Dialect::Java, p, a, case, asks) == read_pattern_of(
            Dialect::Java,
            p,
            b,
            case,
            asks,
        ));
    }
}

/// What a letter case has where it is one that a text has after it was pushed.
proof fn lemma_push_contains(s: Text, c: char, of: char)
    ensures
        s.push(c).contains(of) == (s.contains(of) || c == of),
{
    let all = s.push(c);
    if s.contains(of) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == of;
        assert(all[i] == of);
    }
    if c == of {
        assert(all[s.len() as int] == of);
    }
}

/// One text before another before what may be none.
proof fn lemma_behind(a: Text, b: Text, rest: Option<Text>)
    ensures
        behind(a, behind(b, rest)) == behind(a + b, rest),
{
    if let Some(t) = rest {
        assert(a + (b + t) =~= (a + b) + t);
    }
}

/// The flags of an operator that searches by a regular expression.
pub(super) open(super) spec fn flags_of(op: means::Op) -> Text {
    match op {
        means::Op::Regex(_, flags, _) => flags,
        _ => Seq::empty(),
    }
}

/// Two values read as texts, of which the second is one.
proof fn lemma_as_texts(op: means::Op, a: Value, pattern: Text)
    requires
        op is Regex,
        one(a) == a,
        !(a is Missing),
    ensures
        converted(conversion(op, Some(As::Str)), a, Value::Str(pattern)) == match as_text(a) {
            Some(s) => Some((Value::Str(s), Value::Str(pattern))),
            None => None,
        },
{
    hide(opentide_semantics::text::read_number);
    assert(as_text(Value::Str(pattern)) == Some(pattern));
}

/// What the operator on two texts says.
proof fn lemma_on_regex(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    s: Text,
    pattern: Text,
)
    requires
        op matches means::Op::Regex(d, _, span) && d == means::Choice::Set(Dialect::Java) && span
            == means::Choice::Set(Span::Part),
    ensures
        (on_texts(e, own, op, case, s, pattern) is True) == (regex_matches(
            Dialect::Java,
            pattern,
            flags_of(op),
            case,
            Asks::Part,
            s,
        ) matches Some(of) && of.len() > 0),
{
    hide(regex_matches);
    reveal(on_texts);
}

/// The definition compares the text of a value by the operator on texts.
proof fn lemma_compared_as_texts(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    v: Value,
    pattern: Text,
)
    requires
        op is Regex,
    ensures
        compare(e, own, asking(op, case, Some(As::Str)), v, Value::Str(pattern)) == match as_text(
            v,
        ) {
            Some(s) => on_texts(e, own, op, case, s, pattern),
            None => opentide_semantics::truth::Truth::Unknown,
        },
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::value::key);
    hide(opentide_semantics::test::in_network);
    hide(opentide_semantics::test::folded);
    hide(converted);
    reveal(compare);
    opentide_semantics::value::lemma_one_is_settled(v);
    let a = one(v);
    let asked = asking(op, case, Some(As::Str));
    assert(as_text(a) == as_text(v));
    assert(one(Value::Str(pattern)) == Value::Str(pattern));
    assert(asked.op == op && opentide_semantics::env::taken(e, asked.case) == case);
    assert(opentide_semantics::env::taken_if(e, asked.convert) == Some(As::Str));
    if !(a is Missing) {
        lemma_as_texts(op, a, pattern);
    }
}

/// A regular expression is found in a value's text as the definition's operator
/// says.
pub(super) proof fn lemma_regex_compare(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    v: Value,
    pattern: Text,
)
    requires
        op matches means::Op::Regex(d, _, span) && d == means::Choice::Set(Dialect::Java) && span
            == means::Choice::Set(Span::Part),
    ensures
        (compare(e, own, asking(op, case, Some(As::Str)), v, Value::Str(pattern)) is True) == (
        as_text(v) matches Some(s) && (regex_matches(
            Dialect::Java,
            pattern,
            flags_of(op),
            case,
            Asks::Part,
            s,
        ) matches Some(of) && of.len() > 0)),
{
    hide(regex_matches);
    hide(compare);
    lemma_compared_as_texts(e, own, op, case, v, pattern);
    if let Some(s) = as_text(v) {
        lemma_on_regex(e, own, op, case, s, pattern);
    }
}

} // verus!
