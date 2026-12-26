//! Falco's terms, as the Sysdig block's constraints judge them
//! (`sysdig-1.0`, "Constraints", and Falco's own list expansion): the
//! operators, modifiers, priorities, keywords, and the string rules over
//! them.
//!
//! One copy for both engines: opentide-schema's `sysdig_rule_shape` (the
//! CLI's model, on the YAML node tree, [`crate::node`]) and opentide-analysis's `tide::sysdig` module
//! (the language server's findings, its own walk of the same tree) call these, so
//! the editor and `validate` cannot drift apart on an operator, a priority
//! or a name. What each keeps is how it walks its own value type and where
//! it places a finding.
//!
//! Proved with Verus (#2608, `.agents/skills/verus/SKILL.md`): [`upsert`]
//! keeps the names in order, appending a new one, so unique names stay
//! unique; [`resolve_list`] is Falco's (`resolve`, which `opentide-falco`'s
//! expansion is proved against too); [`flatten_lists`] is Falco's
//! `compile_list_infos` over the block's lists (`flatten_spec`: an item is
//! expanded one level, exactly when it names a list whose index is below the
//! naming list's visibility), its names unique and every list at most
//! [`EXPANSION_LIMIT`] long; [`value_passes`] replaces exactly the members
//! equal to a list's name (`passes_spec`) (`cargo xtask verify`). A normal
//! build erases the specs and proofs.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// Falco's priorities, lower case (`sysdig_priority`).
pub const PRIORITIES: [&str; 9] = [
    "emergency",
    "alert",
    "critical",
    "error",
    "warning",
    "notice",
    "informational",
    "info",
    "debug",
];

/// Keys a tuning inherits from the rule it tunes (`sysdig_tuning_keys`).
pub const TUNING_FORBIDDEN: [&str; 5] = ["output", "priority", "policies", "source", "name"];

/// `parser::supported_operators()`: Falco's comparison operators.
pub const OPERATORS: [&str; 20] = [
    "exists",
    "<=",
    "<",
    ">=",
    ">",
    "==",
    "=",
    "!=",
    "glob",
    "iglob",
    "contains",
    "icontains",
    "bcontains",
    "startswith",
    "bstartswith",
    "endswith",
    "regex",
    "intersects",
    "in",
    "pmatch",
];

/// Operators whose right-hand side is a value list.
pub const LIST_OPERATORS: [&str; 3] = ["intersects", "in", "pmatch"];

/// The operators a [`MODIFIERS`] word may follow.
pub const MODIFIABLE_OPERATORS: [&str; 12] = [
    "=",
    "==",
    "!=",
    "contains",
    "icontains",
    "bcontains",
    "startswith",
    "bstartswith",
    "endswith",
    "glob",
    "iglob",
    "regex",
];

/// The modifiers a [`MODIFIABLE_OPERATORS`] operator takes (`= oneof`).
pub const MODIFIERS: [&str; 3] = ["oneof", "anyof", "allof"];

/// Words that never name a block macro or list: the keywords and the
/// operators written as words.
pub const RESERVED_WORDS: [&str; 6] = ["and", "or", "not", "in", "exists", "val"];

/// Falco's blanks (`resolve_list`, `normalize_comp`): ASCII space, tab and
/// the two line ends.
pub const BLANKS: [char; 4] = [' ', '\t', '\n', '\r'];

/// A string with nothing but whitespace: a blank name or value is a fault.
pub fn is_blank(text: &str) -> bool {
    text.trim().is_empty()
}

/// Falco's `normalize_comp`: leading and trailing [`BLANKS`] stripped.
pub fn normalize_comp(comp: &str) -> &str {
    comp.trim_matches(BLANKS)
}

/// Falco's `is_str_operator_with_modifier`: `<op> oneof|anyof|allof`, split
/// at the first space.
pub fn is_modified_operator(op: &str) -> bool {
    op.split_once(' ').is_some_and(|(head, modifier)| {
        MODIFIABLE_OPERATORS.contains(&head) && MODIFIERS.contains(&modifier)
    })
}

/// An operator an exception's `comps` may use.
pub fn is_exception_operator(op: &str) -> bool {
    OPERATORS.contains(&op) || is_modified_operator(op)
}

/// Falco's `is_operator_for_list`: the comparison takes a value list.
pub fn is_list_comparison(op: &str) -> bool {
    LIST_OPERATORS.contains(&op) || is_modified_operator(op)
}

/// `sysdig_definition_name`: `[A-Za-z_][A-Za-z0-9_]*`, not a keyword, and not
/// an operator written as a word.
pub fn definition_name_ok(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        && !RESERVED_WORDS.contains(&name)
        && !(OPERATORS.contains(&name) && name.chars().all(char::is_alphabetic))
}

/// `sysdig_priority`: a Falco priority, any case, around whitespace.
pub fn priority_ok(text: &str) -> bool {
    PRIORITIES.contains(&text.trim().to_lowercase().as_str())
}

/// A Falco event source name, `[a-z][a-z0-9_]*` (sysdig-1.0's `sysdig_source`;
/// sysdig-1.1 names the sources instead, `crate::sysdig`).
pub fn source_ok(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|first| first.is_ascii_lowercase())
        && chars.all(|ch| ch.is_ascii_lowercase() || ch.is_ascii_digit() || ch == '_')
}

/// `resolve_list`'s blanks ([`BLANKS`]).
#[verus_spec(r => ensures r == blank_char(ch))]
fn blank(ch: char) -> bool {
    matches!(ch, ' ' | '\t' | '\n' | '\r')
}

/// `resolve_list`'s delimiters: the blanks, `(`, `)`, `,` and `=`.
#[verus_spec(r => ensures r == delimiter_char(ch))]
fn delimiter(ch: char) -> bool {
    blank(ch) || matches!(ch, '(' | ')' | ',' | '=')
}

/// Whether `name`, which is not empty, stands in `text` at `at`.
#[verus_spec(r =>
    requires
        0 < name@.len(),
        at + name@.len() <= text@.len(),
    ensures
        r == chars_at(text@, name@, at as int),
)]
fn stands_at(text: &[char], name: &[char], at: usize) -> bool {
    let (_, rest) = text.split_at(at);
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= name@.len(),
            rest@ == text@.skip(at as int),
            at + name@.len() <= text@.len(),
            forall|j: int| 0 <= j < k ==> text@[at + j] == name@[j],
        decreases name@.len() - k,
    ))]
    while k < name.len() {
        if rest[k] != name[k] {
            proof! {
                assert(text@.subrange(at as int, at + name@.len())[k as int] == text@[at + k]);
            }
            return false;
        }
        k += 1;
    }
    proof! {
        assert(text@.subrange(at as int, at + name@.len()) =~= name@);
    }
    true
}

/// The first index at or after `from` where `name` occurs in `text`.
#[verus_spec(r =>
    ensures
        match r {
            Some(at) => find_spec(text@, name@, from as int) == Some(at as int),
            None => find_spec(text@, name@, from as int) is None,
        },
)]
fn find(text: &[char], name: &[char], from: usize) -> Option<usize> {
    if name.is_empty() || from > text.len() {
        return None;
    }
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < name@.len(),
            from <= at <= text@.len(),
            find_spec(text@, name@, from as int) == find_spec(text@, name@, at as int),
        decreases text@.len() - at,
    ))]
    while name.len() <= text.len() - at {
        if stands_at(text, name, at) {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Whether `name` at `start..end` has a delimiter (or the text's edge) on
/// each side.
#[verus_spec(r =>
    requires
        start <= text@.len(),
    ensures
        r == stands_alone(text@, start as int, end as int),
)]
fn delimited(text: &[char], start: usize, end: usize) -> bool {
    (start == 0 || delimiter(text[start - 1])) && (end >= text.len() || delimiter(text[end]))
}

/// Falco's `quote_item`: double-quoted when it holds a space and is not
/// quoted already.
#[verus_spec(r => ensures r@ == quote(item@))]
pub fn quote_item(item: &str) -> String {
    let mut out = String::new();
    push_quoted(&mut out, item);
    proof! { assert(out@ =~= quote(item@)); }
    out
}

/// `out` with `item` quoted after it.
#[expect(
    clippy::while_let_loop,
    reason = "the loop carries its invariant, and the proof block sits in the else branch"
)]
#[verus_spec(ensures final(out)@ == old(out)@ + quote(item@))]
fn push_quoted(out: &mut String, item: &str) {
    proof_decl! { let ghost all = item@; }
    let opens = match item.chars().next() {
        Some(c) => c == '"' || c == '\'',
        None => false,
    };
    let mut space = false;
    if !opens {
        let mut it = item.chars();
        proof_decl! { let ghost mut k: int = 0; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= k <= all.len(),
                !all.take(k).contains(' '),
            invariant_except_break
                it.obeys_prophetic_iter_laws(),
                it.remaining() == all.subrange(k, all.len() as int),
                !space,
            ensures
                space == all.contains(' '),
            decreases it.remaining().len(),
        ))]
        loop {
            let Some(c) = it.next() else {
                proof! {
                    assert(all.take(k) =~= all);
                }
                break;
            };
            proof! {
                assert(c == all[k]);
            }
            if c == ' ' {
                space = true;
                break;
            }
            proof! {
                assert forall|i: int| 0 <= i < k + 1 implies #[trigger] all.take(k + 1)[i] != ' ' by {
                    if i < k {
                        assert(all.take(k)[i] == all.take(k + 1)[i]);
                    }
                }
                k = k + 1;
            }
        }
    }
    if space {
        out.push('"');
        out.push_str(item);
        out.push('"');
        proof! {
            assert(final(out)@ =~= old(out)@ + quote(item@));
        }
    } else {
        out.push_str(item);
    }
}

/// The items Falco writes for a list: from the first that is not empty. Its
/// `resolve_list` puts `, ` before an item only once it has written something,
/// so the empty items at the start of a list leave nothing.
#[verus_spec(r => ensures texts(r@) == written(texts(items@)))]
pub fn written_items(items: &[String]) -> &[String] {
    let mut first = 0;
    proof! { assert(texts(items@).skip(0) =~= texts(items@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first <= items@.len(),
            written(texts(items@)) == written(texts(items@).skip(first as int)),
        decreases items@.len() - first,
    ))]
    while first < items.len() && items[first].is_empty() {
        proof! {
            assert(texts(items@).skip(first as int).drop_first() =~= texts(items@).skip(first + 1));
        }
        first += 1;
    }
    let (_, rest) = items.split_at(first);
    proof! {
        assert(texts(rest@) =~= texts(items@).skip(first as int));
    }
    rest
}

/// Falco's substitute for a list's name: its [`written_items`], quoted and
/// joined with `", "`.
#[verus_spec(r => ensures r@ == substitute_spec(texts(items@)))]
pub fn substitute(items: &[String]) -> String {
    let items = written_items(items);
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= items@.len(),
            out@ == joined(texts(items@.take(i as int))),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof! {
            assert(texts(items@.take(i + 1)).drop_last() =~= texts(items@.take(i as int)));
        }
        if i > 0 {
            out.push(',');
            out.push(' ');
        }
        push_quoted(&mut out, items[i].as_str());
        proof! {
            assert(texts(items@.take(i + 1)).last() == items@[i as int]@);
            if i == 0 {
                assert(out@ =~= quote(items@[0]@));
            } else {
                assert(out@ =~= joined(texts(items@.take(i as int))) + seq![',', ' '] + quote(items@[i as int]@));
            }
        }
        i += 1;
    }
    proof! {
        assert(items@.take(items@.len() as int) =~= items@);
    }
    out
}

/// The characters of `text`.
#[expect(
    clippy::while_let_loop,
    reason = "the loop carries its invariant, and Verus has no `while let`"
)]
#[verus_spec(r => ensures r@ == text@)]
fn chars_of(text: &str) -> Vec<char> {
    proof_decl! { let ghost all = text@; }
    let mut out = Vec::new();
    let mut it = text.chars();
    proof_decl! { let ghost mut k: int = 0; }
    proof! { assert(all.subrange(0, all.len() as int) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= all.len(),
            out@ == all.take(k),
        invariant_except_break
            it.obeys_prophetic_iter_laws(),
            it.remaining() == all.subrange(k, all.len() as int),
        ensures
            out@ == all,
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(c) = it.next() else {
            proof! {
                assert(all.take(k) =~= all);
            }
            break;
        };
        proof! {
            assert(c == all[k]);
            assert(all.take(k + 1) =~= all.take(k).push(c));
            k = k + 1;
        }
        out.push(c);
    }
    out
}

/// `from[start..end]` after `out`.
#[verus_spec(
    requires
        start <= end <= from@.len(),
    ensures
        final(out)@ == old(out)@ + from@.subrange(start as int, end as int),
)]
fn copy_to(out: &mut Vec<char>, from: &[char], start: usize, end: usize) {
    let mut i = start;
    proof! { assert(old(out)@ + from@.subrange(start as int, start as int) =~= old(out)@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= end <= from@.len(),
            out@ == old(out)@ + from@.subrange(start as int, i as int),
        decreases end - i,
    ))]
    while i < end {
        out.push(from[i]);
        proof! {
            assert(old(out)@ + from@.subrange(start as int, i + 1) =~= (old(out)@ + from@.subrange(
                start as int,
                i as int,
            )).push(from@[i as int]));
        }
        i += 1;
    }
}

/// `out` without the blanks at its end.
#[verus_spec(
    ensures
        final(out)@ == trimmed(old(out)@),
)]
fn trim_blanks(out: &mut Vec<char>) {
    proof! { assert(old(out)@.take(old(out)@.len() as int) =~= old(out)@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() <= old(out)@.len(),
            out@ == old(out)@.take(out@.len() as int),
            skip_left(old(out)@, out@.len() as int) == skip_left(old(out)@, old(out)@.len() as int),
        decreases out@.len(),
    ))]
    while !out.is_empty() && blank(out[out.len() - 1]) {
        out.pop();
        proof! {
            assert(out@ =~= old(out)@.take(out@.len() as int));
        }
    }
}

/// Writes `sub` in place of the name that follows `out` and ends at `end` in
/// `text`, with the blanks around the name and, with nothing to write, a
/// comma beside it. Gives where the text goes on, and whether a blank was
/// written before `sub`.
#[verus_spec(r =>
    requires
        end <= text@.len(),
    ensures
        final(out)@ == written_at(kept_before(old(out)@, sub@.len() == 0), sub@),
        r.0 == behind(old(out)@, text@, end as int, sub@.len() == 0),
        r.1 == (kept_before(old(out)@, sub@.len() == 0).len() > 0),
        end <= r.0 <= text@.len(),
)]
fn substitute_at(out: &mut Vec<char>, text: &[char], end: usize, sub: &[char]) -> (usize, bool) {
    trim_blanks(out);
    let mut stop = end;
    proof! { lemma_skip_right(text@, end as int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= stop <= text@.len(),
            skip_right(text@, stop as int) == skip_right(text@, end as int),
        decreases text@.len() - stop,
    ))]
    while stop < text.len() && blank(text[stop]) {
        stop += 1;
    }
    if sub.is_empty() {
        if !out.is_empty() && out[out.len() - 1] == ',' {
            out.pop();
        } else if stop < text.len() && text[stop] == ',' {
            stop += 1;
        }
    }
    let lead = !out.is_empty();
    proof_decl! { let ghost kept = out@; }
    if lead {
        out.push(' ');
    }
    copy_to(out, sub, 0, sub.len());
    out.push(' ');
    proof! {
        assert(sub@.subrange(0, sub@.len() as int) =~= sub@);
        assert(out@ =~= written_at(kept, sub@));
    }
    (stop, lead)
}

/// Falco's `resolve_list`: `name` replaced by `items` in `condition`, where it
/// occurs between delimiters. The blanks around an occurrence are consumed
/// and it becomes `" " + items + " "` (no leading blank at the start of the
/// text); with nothing to write, one comma beside it goes, the left one first.
/// The search goes on behind what was written, so one pass writes the result.
#[expect(
    clippy::while_let_loop,
    reason = "the loop carries its invariant, and Verus has no `while let`"
)]
#[verus_spec(r =>
    ensures
        r@ == resolve(condition@, name@, substitute_spec(texts(items@))),
)]
pub fn resolve_list(condition: &str, name: &str, items: &[String]) -> String {
    let name_chars = chars_of(name);
    let text = chars_of(condition);
    let substituted = substitute(items);
    let sub = chars_of(substituted.as_str());
    proof_decl! { let ghost t = condition@; }
    proof_decl! { let ghost n = name@; }
    proof_decl! { let ghost s = substitute_spec(texts(items@)); }
    let mut out: Vec<char> = Vec::new();
    // The bytes of `text` before `copied` are in `out`, and the search goes on
    // at `next`.
    let mut copied: usize = 0;
    let mut next: usize = 0;
    proof! { assert(out@ + t.skip(0) =~= t); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            copied <= text@.len(),
            text@ == t,
            name_chars@ == n,
            sub@ == s,
        invariant_except_break
            copied <= next,
            next <= text@.len(),
            resolve_from(out@ + t.skip(copied as int), n, s, out@.len() + next - copied)
                == resolve(t, n, s),
        ensures
            out@ + t.skip(copied as int) == resolve(t, n, s),
        decreases text@.len() - next,
    ))]
    loop {
        proof! {
            lemma_find_behind(out@, t, n, copied as int, next as int);
        }
        let Some(found) = find(text.as_slice(), name_chars.as_slice(), next) else {
            proof! {
                lemma_resolve_none(out@ + t.skip(copied as int), n, s, out@.len() + next - copied);
            }
            break;
        };
        proof! {
            lemma_find(t, n, next as int);
            lemma_copied(out@, t, copied as int, found as int);
        }
        proof_decl! { let ghost from = out@.len() + next - copied; }
        copy_to(&mut out, text.as_slice(), copied, found);
        copied = found;
        let end = found + name_chars.len();
        proof! {
            lemma_step(out@, t, found as int, n, s, from);
        }
        if (out.is_empty() || delimiter(out[out.len() - 1]))
            && (end >= text.len() || delimiter(text[end]))
        {
            let (stop, lead) = substitute_at(&mut out, text.as_slice(), end, sub.as_slice());
            proof! {
                lemma_skip_right(t, end as int);
            }
            copied = stop;
            // Falco's `find(name, start + 1)`: with no blank written before the
            // items, one character of the rest is passed over.
            next = if lead || stop >= text.len() {
                stop
            } else {
                stop + 1
            };
            proof! {
                let u = out@ + t.skip(stop as int);
                if !lead && stop >= t.len() {
                    assert(find_spec(u, n, out@.len() as int) is None);
                    assert(find_spec(u, n, out@.len() + 1int) is None);
                }
            }
        } else {
            next = found + 1;
        }
    }
    copy_to(&mut out, text.as_slice(), copied, text.len());
    proof! {
        assert(t.subrange(copied as int, t.len() as int) =~= t.skip(copied as int));
    }
    string_of(out.as_slice())
}

/// The text of `chars`.
#[verus_spec(r => ensures r@ == chars@)]
fn string_of(chars: &[char]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(out@ =~= chars@.take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chars@.len(),
            out@ == chars@.take(i as int),
        decreases chars@.len() - i,
    ))]
    while i < chars.len() {
        out.push(chars[i]);
        proof! { assert(chars@.take(i + 1) =~= chars@.take(i as int).push(chars@[i as int])); }
        i += 1;
    }
    proof! { assert(chars@.take(chars@.len() as int) =~= chars@); }
    out
}

/// `occurs`: whether [`resolve_list`] would replace an occurrence of `name`
/// in `text`.
pub fn occurs(text: &str, name: &str) -> bool {
    let name: Vec<char> = name.chars().collect();
    let text: Vec<char> = text.chars().collect();
    let mut next = find(&text, &name, 0);
    while let Some(start) = next {
        if delimited(&text, start, start + name.len()) {
            return true;
        }
        next = find(&text, &name, start + 1);
    }
    false
}

/// How many items a list or a value list may expand to, and (times 16) how
/// many bytes a macro's condition may grow to with the lists resolved: a
/// block whose lists name later lists over and over grows exponentially.
/// Far above any rule; a bound so a crafted file cannot exhaust memory.
#[verus_verify]
pub const EXPANSION_LIMIT: usize = 100_000;

/// Whether `a` and `b` are the same text.
#[verus_spec(r => ensures r == (a@ == b@))]
fn same(a: &str, b: &str) -> bool {
    a == b
}

/// The first entry of `entries` named `name`.
#[verus_spec(r =>
    ensures
        r is Some == (index_of(names(entries@), name@) >= 0),
        r matches Some(at) ==> at == index_of(names(entries@), name@),
)]
fn entry_named<T>(entries: &[(String, T)], name: &str) -> Option<usize> {
    proof! {
        lemma_index_of(names(entries@), name@);
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= entries.len(),
            forall|j: int| 0 <= j < at ==> #[trigger] names(entries@)[j] != name@,
        decreases entries.len() - at,
    ))]
    while at < entries.len() {
        if same(entries[at].0.as_str(), name) {
            proof! {
                let ns = names(entries@);
                lemma_index_of(ns, name@);
                assert(ns[at as int] == entries@[at as int].0@);
                assert(ns[at as int] == name@);
                assert(index_of(ns, name@) >= 0);
                assert(ns[index_of(ns, name@)] == name@);
                assert(index_of(ns, name@) == at);
            }
            return Some(at);
        }
        at += 1;
    }
    None
}

/// A dictionary's `d[name] = value`: replaced in place, or appended.
///
/// Proved: the names stay in their order, `name` appended when it is new, so
/// names that were unique stay unique.
#[verus_spec(
    ensures
        ({
            let at = index_of(names(old(entries)@), name@);
            if at >= 0 {
                final(entries)@ == old(entries)@.update(at, (old(entries)@[at].0, value))
            } else {
                &&& final(entries)@.len() == old(entries)@.len() + 1
                &&& final(entries)@.drop_last() == old(entries)@
                &&& final(entries)@.last().0@ == name@
                &&& final(entries)@.last().1 == value
            }
        }),
        names(final(entries)@) == (if index_of(names(old(entries)@), name@) >= 0 {
            names(old(entries)@)
        } else {
            names(old(entries)@).push(name@)
        }),
        unique(names(old(entries)@)) ==> unique(names(final(entries)@)),
)]
pub fn upsert<T>(entries: &mut Vec<(String, T)>, name: &str, value: T) {
    proof! {
        lemma_index_of(names(entries@), name@);
    }
    proof_decl! { let ghost before = entries@; }
    match entry_named(entries.as_slice(), name) {
        Some(at) => {
            let (known, _) = entries.remove(at);
            entries.insert(at, (known, value));
            proof! {
                assert(entries@ =~= before.update(at as int, (before[at as int].0, value)));
                assert(names(entries@) =~= names(before));
            };
        }
        None => {
            entries.push((name.to_owned(), value));
            proof! {
                assert(entries@.drop_last() =~= before);
                assert(names(entries@) =~= names(before).push(name@));
            };
        }
    }
}

/// The items `earlier` adds after `items`, the result capped at
/// [`EXPANSION_LIMIT`]: as many as fit, so nothing past the cap is copied.
#[verus_spec(
    requires
        old(items).len() <= EXPANSION_LIMIT,
    ensures
        texts(final(items)@) == capped(texts(old(items)@) + texts(earlier@)),
        final(items).len() <= EXPANSION_LIMIT,
)]
fn extend_capped(items: &mut Vec<String>, earlier: &[String]) {
    let room = EXPANSION_LIMIT - items.len();
    let take = if earlier.len() < room {
        earlier.len()
    } else {
        room
    };
    items.reserve(take);
    proof_decl! { let ghost before = items@; }
    let mut k = 0;
    proof! { assert(texts(before) + texts(earlier@).take(0) =~= texts(before)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= take <= earlier.len(),
            take <= EXPANSION_LIMIT - before.len(),
            items@.len() == before.len() + k,
            texts(items@) == texts(before) + texts(earlier@).take(k as int),
        decreases take - k,
    ))]
    while k < take {
        proof_decl! { let ghost prev = items@; }
        items.push(earlier[k].clone());
        proof! {
            assert(items@ == prev.push(earlier@[k as int]));
            assert(texts(items@) =~= texts(prev).push(earlier@[k as int]@));
            assert(texts(earlier@).take(k + 1) =~= texts(earlier@).take(k as int).push(
                earlier@[k as int]@,
            ));
            assert(texts(before) + texts(earlier@).take(k + 1) =~= (texts(before) + texts(
                earlier@,
            ).take(k as int)).push(earlier@[k as int]@));
        }
        k += 1;
    }
    proof! {
        let whole = texts(before) + texts(earlier@);
        if whole.len() > EXPANSION_LIMIT {
            assert(texts(items@) =~= whole.take(EXPANSION_LIMIT as int));
        } else {
            assert(texts(items@) =~= whole);
        }
    };
}

/// `raw` expanded once against the lists of `flat`, which it sees.
#[verus_spec(items =>
    ensures
        texts(items@) == expand_spec(lists_view(flat@), texts(raw@)),
        items.len() <= EXPANSION_LIMIT,
)]
fn expand(flat: &[(String, Vec<String>)], raw: &[String]) -> Vec<String> {
    proof_decl! { let ghost view = lists_view(flat@); }
    proof! {
        assert(view.map_values(|e: (Seq<char>, Seq<Seq<char>>)| e.0) =~= names(flat@));
    }
    let mut items: Vec<String> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= raw.len(),
            view == lists_view(flat@),
            view.map_values(|e: (Seq<char>, Seq<Seq<char>>)| e.0) == names(flat@),
            texts(items@) == expand_spec(view, texts(raw@).take(k as int)),
            items.len() <= EXPANSION_LIMIT,
        decreases raw.len() - k,
    ))]
    while k < raw.len() {
        let item = &raw[k];
        proof_decl! { let ghost before = texts(items@); }
        proof! {
            assert(texts(raw@).take(k + 1).drop_last() =~= texts(raw@).take(k as int));
            assert(texts(raw@).take(k + 1).last() == item@);
        }
        proof! {
            lemma_index_of(names(flat@), item@);
        }
        match entry_named(flat, item.as_str()) {
            Some(at) => {
                extend_capped(&mut items, &flat[at].1);
                proof! {
                    assert(view[at as int].1 == texts(flat@[at as int].1@));
                };
            }
            None => {
                proof_decl! { let ghost prev = items@; }
                items.push(item.clone());
                proof! {
                    assert(items@ == prev.push(*item));
                    assert(texts(items@) =~= before + seq![item@]);
                }
                if items.len() > EXPANSION_LIMIT {
                    items.truncate(EXPANSION_LIMIT);
                    proof! {
                        assert(texts(items@) =~= (before + seq![item@]).take(
                            EXPANSION_LIMIT as int,
                        ));
                    };
                }
            }
        }
        k += 1;
    }
    proof! {
        assert(texts(raw@).take(raw.len() as int) =~= texts(raw@));
    }
    items
}

/// The block's lists as Falco's collector holds them (`define_info`), a name
/// that comes again replacing the items in its first place, and for each the
/// number of lists whose index is below its visibility: those first defined
/// before its last definition.
#[verus_spec(r =>
    ensures
        lists_view(r.0@) == defined(lists_view(lists@)),
        r.1@.len() == r.0@.len(),
        unique(names(r.0@)),
        forall|i: int| 0 <= i < r.1@.len() ==> #[trigger] r.1@[i] == seen(lists_view(lists@))[i]
            && r.1@[i] <= r.0@.len(),
        seen(lists_view(lists@)).len() == r.0@.len(),
)]
fn collect(lists: &[(String, Vec<String>)]) -> (Vec<(String, Vec<String>)>, Vec<usize>) {
    let mut held: Vec<(String, Vec<String>)> = Vec::new();
    let mut below: Vec<usize> = Vec::new();
    let mut k = 0;
    proof! { assert(lists_view(held@) =~= defined(lists_view(lists@).take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= lists.len(),
            lists_view(held@) == defined(lists_view(lists@).take(k as int)),
            below@.len() == held@.len(),
            seen(lists_view(lists@).take(k as int)).len() == held@.len(),
            unique(names(held@)),
            forall|i: int| 0 <= i < below@.len() ==> #[trigger] below@[i] == seen(
                lists_view(lists@).take(k as int),
            )[i] && below@[i] <= held@.len(),
        decreases lists.len() - k,
    ))]
    while k < lists.len() {
        let (name, raw) = &lists[k];
        let count = held.len();
        proof_decl! { let ghost before = held@; }
        proof_decl! { let ghost below_before = below@; }
        proof! {
            lemma_index_of(names(held@), name@);
        }
        match entry_named(held.as_slice(), name.as_str()) {
            Some(at) => {
                below[at] = count;
            }
            None => below.push(count),
        }
        let items = copied_items(raw.as_slice());
        proof_decl! { let ghost items_view = texts(items@); }
        upsert(&mut held, name.as_str(), items);
        proof! {
            let prefix = lists_view(lists@).take(k + 1);
            assert(prefix.drop_last() =~= lists_view(lists@).take(k as int));
            assert(prefix.last() == (name@, texts(raw@)));
            let view = lists_view(before);
            assert(view.map_values(|e: (Seq<char>, Seq<Seq<char>>)| e.0) =~= names(before));
            let at = index_of(names(before), name@);
            lemma_index_of(names(before), name@);
            if at >= 0 {
                assert(names(before)[at] == before[at].0@);
                assert(lists_view(held@) =~= view.update(at, (name@, items_view)));
            } else {
                assert(held@.len() == before.len() + 1);
                assert forall|i: int| 0 <= i < before.len() implies #[trigger] held@[i] == before[i] by {
                    assert(held@.drop_last()[i] == held@[i]);
                }
                assert(lists_view(held@) =~= view.push((name@, items_view)));
            }
        }
        k += 1;
    }
    proof! {
        assert(lists_view(lists@).take(lists.len() as int) =~= lists_view(lists@));
    }
    (held, below)
}

/// A copy of `items`.
#[verus_spec(r => ensures texts(r@) == texts(items@))]
fn copied_items(items: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::with_capacity(items.len());
    let mut i = 0;
    proof! { assert(texts(out@) =~= texts(items@).take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            texts(out@) == texts(items@).take(i as int),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof_decl! { let ghost prev = out@; }
        out.push(items[i].clone());
        proof! {
            assert(out@ == prev.push(items@[i as int]));
            assert(texts(out@) =~= texts(prev).push(items@[i as int]@));
            assert(texts(items@).take(i + 1) =~= texts(items@).take(i as int).push(items@[i as int]@));
        }
        i += 1;
    }
    proof! { assert(texts(items@).take(items@.len() as int) =~= texts(items@)); }
    out
}

/// Falco's `compile_list_infos` over a block's lists, in block order: an item
/// that names a list whose index is below the naming list's visibility becomes
/// that list's items as they are written, and only that once. A later list of
/// the same name replaces the earlier one in place, and moves its visibility.
///
/// Proved: the result is `flatten_spec` of the lists, its names are unique,
/// and every list holds at most [`EXPANSION_LIMIT`] items.
#[verus_spec(flat =>
    ensures
        lists_view(flat@) == flatten_spec(lists_view(lists@)),
        unique(names(flat@)),
        forall|i: int| 0 <= i < flat.len() ==> (#[trigger] flat@[i]).1.len() <= EXPANSION_LIMIT,
)]
pub fn flatten_lists(lists: &[(String, Vec<String>)]) -> Vec<(String, Vec<String>)> {
    let (held, below) = collect(lists);
    proof_decl! { let ghost d = lists_view(held@); }
    proof_decl! { let ghost whole = flatten_spec(lists_view(lists@)); }
    let mut flat: Vec<(String, Vec<String>)> = Vec::new();
    let mut k = 0;
    proof! { assert(lists_view(flat@) =~= whole.take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= held.len(),
            d == lists_view(held@),
            d == defined(lists_view(lists@)),
            whole == flatten_spec(lists_view(lists@)),
            whole.len() == held.len(),
            below@.len() == held@.len(),
            unique(names(held@)),
            forall|i: int| 0 <= i < below@.len() ==> #[trigger] below@[i] == seen(lists_view(lists@))[i]
                && below@[i] <= held@.len(),
            lists_view(flat@) == whole.take(k as int),
            flat@.len() == k,
            forall|i: int| 0 <= i < flat.len() ==> (#[trigger] flat@[i]).1.len() <= EXPANSION_LIMIT,
        decreases held.len() - k,
    ))]
    while k < held.len() {
        let (name, raw) = &held[k];
        let (visible, _) = held.as_slice().split_at(below[k]);
        let items = expand(visible, raw.as_slice());
        proof_decl! { let ghost before = flat@; }
        flat.push((name.clone(), items));
        proof! {
            assert(lists_view(visible@) =~= d.take(below@[k as int] as int));
            assert(flat@ == before.push(flat@.last()));
            assert(lists_view(flat@) =~= lists_view(before).push((name@, texts(items@))));
            assert(whole[k as int] == (name@, texts(items@)));
            assert(whole.take(k + 1) =~= whole.take(k as int).push(whole[k as int]));
        }
        k += 1;
    }
    proof! {
        assert(whole.take(held@.len() as int) =~= whole);
        assert(names(flat@) =~= names(held@)) by {
            assert forall|i: int| 0 <= i < flat@.len() implies names(flat@)[i] == names(held@)[i] by {
                assert(lists_view(flat@)[i].0 == flat@[i].0@);
                assert(d[i].0 == held@[i].0@);
            }
        }
    }
    flat
}

/// `items` pushed after `current` as members, until it holds
/// [`EXPANSION_LIMIT`] of them.
#[verus_spec(
    with
        Ghost(done): Ghost<Seq<Option<Seq<char>>>>
    requires
        values_view(old(current)@) == capped(done),
        old(current).len() <= EXPANSION_LIMIT,
    ensures
        values_view(final(current)@) == capped(
            done + texts(items@).map_values(|item: Seq<char>| Some(item)),
        ),
        final(current).len() <= EXPANSION_LIMIT,
)]
fn push_items(current: &mut Vec<Option<String>>, items: &[String]) {
    proof_decl! { let ghost replaced = texts(items@).map_values(|item: Seq<char>| Some(item)); }
    proof! {
        assert(done + replaced.take(0) =~= done);
    }
    let room = EXPANSION_LIMIT - current.len();
    current.reserve(if items.len() < room {
        items.len()
    } else {
        room
    });
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= items.len(),
            current.len() <= EXPANSION_LIMIT,
            replaced == texts(items@).map_values(|item: Seq<char>| Some(item)),
            values_view(current@) == capped(done + replaced.take(k as int)),
        decreases items.len() - k,
    ))]
    while k < items.len() && current.len() < EXPANSION_LIMIT {
        proof_decl! { let ghost prev = current@; }
        proof! {
            lemma_capped_short(done + replaced.take(k as int));
        }
        current.push(Some(items[k].clone()));
        proof! {
            assert(replaced.take(k + 1) =~= replaced.take(k as int).push(Some(items@[k as int]@)));
            assert(values_view(current@) =~= values_view(prev).push(Some(items@[k as int]@)));
            assert(done + replaced.take(k + 1) =~= (done + replaced.take(k as int)).push(
                Some(items@[k as int]@),
            ));
        }
        k += 1;
    }
    proof! {
        if k == items.len() {
            assert(replaced.take(k as int) =~= replaced);
        } else {
            let head = done + replaced.take(k as int);
            assert(head.len() >= EXPANSION_LIMIT);
            assert(done + replaced =~= head + replaced.skip(k as int));
            lemma_capped_full(head, replaced.skip(k as int));
        }
    };
}

/// One list's pass over `out`, the result capped at [`EXPANSION_LIMIT`] as it
/// grows (the members past the cap are never copied).
#[verus_spec(current =>
    ensures
        values_view(current@) == capped(pass_spec(values_view(out@), name@, texts(items@))),
        current.len() <= EXPANSION_LIMIT,
)]
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
fn pass(out: Vec<Option<String>>, name: &str, items: &[String]) -> Vec<Option<String>> {
    proof_decl! { let ghost values = values_view(out@); }
    let mut current = Vec::with_capacity(out.len());
    let mut members = out.into_iter();
    proof_decl! { let ghost mut i: int = 0; }
    proof! {
        assert(values.take(0) =~= Seq::<Option<Seq<char>>>::empty());
        assert(values.skip(0) =~= values);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= values.len(),
            values_view(members.remaining()) == values.skip(i),
            values_view(current@) == capped(pass_spec(values.take(i), name@, texts(items@))),
            current.len() <= EXPANSION_LIMIT,
        ensures
            values_view(current@) == capped(pass_spec(values, name@, texts(items@))),
            current.len() <= EXPANSION_LIMIT,
        decreases values.len() - i,
    ))]
    loop {
        proof_decl! { let ghost rest = members.remaining(); }
        let Some(value) = members.next() else {
            proof! {
                assert(values.skip(i).len() == 0);
                assert(values.take(i) =~= values);
            }
            break;
        };
        proof_decl! { let ghost done = pass_spec(values.take(i), name@, texts(items@)); }
        proof! {
            assert(rest.len() > 0);
            assert(values_view(rest).len() == rest.len());
            assert(values.skip(i).len() > 0);
            assert(i < values.len());
            assert(values_view(rest)[0] == values.skip(i)[0]);
            assert(values[i] == values_view(rest)[0]);
            assert(members.remaining() == rest.drop_first());
            assert(values_view(rest.drop_first()) =~= values_view(rest).drop_first());
            assert(values_view(members.remaining()) =~= values.skip(i + 1));
            assert(values.take(i + 1) =~= values.take(i).push(values[i]));
            lemma_pass_push(values.take(i), values[i], name@, texts(items@));
        }
        let is_name = match &value {
            Some(text) => same(text.as_str(), name),
            None => false,
        };
        if is_name {
            proof! {
                assert(values[i] == Some(name@));
            }
            proof_with! { Ghost(done) }
            push_items(&mut current, items);
        } else {
            proof! {
                assert(values_view(seq![value]) =~= seq![values[i]]);
            }
            if current.len() < EXPANSION_LIMIT {
                proof_decl! { let ghost prev = current@; }
                proof! {
                    lemma_capped_short(done);
                }
                current.push(value);
                proof! {
                    assert(values_view(current@) =~= values_view(prev).push(values[i]));
                    assert(done + seq![values[i]] =~= done.push(values[i]));
                };
            } else {
                proof! {
                    lemma_capped_full(done, seq![values[i]]);
                };
            }
        }
        proof! {
            i = i + 1;
        };
    }
    current
}

/// A value list after Falco's `resolve_list` passes, one per (flattened)
/// block list in block order; a member equal to the list's name becomes its
/// [`written_items`]. Each member is its text, or `None` for a list or a
/// mapping, which no pass replaces.
///
/// Proved: the result is `passes_spec`: each pass replaces exactly the
/// members equal to the list's name by its items, and keeps every other
/// member in order; at most [`EXPANSION_LIMIT`] members are kept after each.
#[verus_spec(out =>
    ensures
        values_view(out@) == passes_spec(lists_view(flat_lists@), values_view(values@)),
)]
pub fn value_passes(
    flat_lists: &[(String, Vec<String>)],
    values: Vec<Option<String>>,
) -> Vec<Option<String>> {
    proof_decl! { let ghost start = values_view(values@); }
    let mut out = values;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= flat_lists.len(),
            values_view(out@) == passes_spec(lists_view(flat_lists@).take(k as int), start),
        decreases flat_lists.len() - k,
    ))]
    while k < flat_lists.len() {
        let (name, items) = &flat_lists[k];
        out = pass(out, name.as_str(), written_items(items.as_slice()));
        proof! {
            let prefix = lists_view(flat_lists@).take(k + 1);
            assert(prefix.drop_last() =~= lists_view(flat_lists@).take(k as int));
        }
        k += 1;
    }
    proof! {
        assert(lists_view(flat_lists@).take(flat_lists.len() as int) =~= lists_view(flat_lists@));
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The names of a dictionary's entries, in order.
pub open spec fn names<T>(entries: Seq<(String, T)>) -> Seq<Seq<char>> {
    entries.map_values(|entry: (String, T)| entry.0@)
}

/// No name twice.
pub open spec fn unique(names: Seq<Seq<char>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < names.len() ==> names[i] != names[j]
}

/// The first index of `name` in `names`, or `-1` when it is not there.
pub open spec fn index_of(names: Seq<Seq<char>>, name: Seq<char>) -> int
    decreases names.len(),
{
    if names.len() == 0 {
        -1
    } else if index_of(names.drop_last(), name) >= 0 {
        index_of(names.drop_last(), name)
    } else if names.last() == name {
        names.len() - 1
    } else {
        -1
    }
}

/// `index_of` is the first index of `name`, or `-1` when no entry has it.
proof fn lemma_index_of(names: Seq<Seq<char>>, name: Seq<char>)
    ensures
        -1 <= index_of(names, name) < names.len(),
        index_of(names, name) >= 0 ==> names[index_of(names, name)] == name,
        forall|j: int|
            0 <= j < names.len() && (index_of(names, name) < 0 || j < index_of(names, name))
                ==> #[trigger] names[j] != name,
    decreases names.len(),
{
    if names.len() > 0 {
        let rest = names.drop_last();
        lemma_index_of(rest, name);
        assert forall|j: int|
            0 <= j < names.len() && (index_of(names, name) < 0 || j < index_of(
                names,
                name,
            )) implies #[trigger] names[j] != name by {
            if j < names.len() - 1 {
                assert(names[j] == rest[j]);
            }
        }
    }
}

/// A dictionary's `d[name] = value` over its view: the entry named `name`
/// takes `value` in place, or `(name, value)` is appended.
pub open spec fn upserted<V>(entries: Seq<(Seq<char>, V)>, name: Seq<char>, value: V) -> Seq<
    (Seq<char>, V),
> {
    let at = index_of(entries.map_values(|e: (Seq<char>, V)| e.0), name);
    if at >= 0 {
        entries.update(at, (name, value))
    } else {
        entries.push((name, value))
    }
}

/// A list's items, as text.
pub open spec fn texts(items: Seq<String>) -> Seq<Seq<char>> {
    items.map_values(|item: String| item@)
}

/// Lists, as text.
pub open spec fn lists_view(lists: Seq<(String, Vec<String>)>) -> Seq<(Seq<char>, Seq<Seq<char>>)> {
    lists.map_values(|list: (String, Vec<String>)| (list.0@, texts(list.1@)))
}

/// At most [`EXPANSION_LIMIT`] items: `s` truncated there.
pub open spec fn capped<A>(s: Seq<A>) -> Seq<A> {
    if s.len() > EXPANSION_LIMIT {
        s.take(EXPANSION_LIMIT as int)
    } else {
        s
    }
}

/// What a list item stands for among the lists it sees: the items of the list
/// it names, or itself.
pub open spec fn item_spec(flat: Seq<(Seq<char>, Seq<Seq<char>>)>, item: Seq<char>) -> Seq<
    Seq<char>,
> {
    let at = index_of(flat.map_values(|e: (Seq<char>, Seq<Seq<char>>)| e.0), item);
    if at >= 0 {
        flat[at].1
    } else {
        seq![item]
    }
}

/// A list's items expanded once against the lists it sees, in order,
/// truncated at [`EXPANSION_LIMIT`] after each item.
pub open spec fn expand_spec(flat: Seq<(Seq<char>, Seq<Seq<char>>)>, raw: Seq<Seq<char>>) -> Seq<
    Seq<char>,
>
    decreases raw.len(),
{
    if raw.len() == 0 {
        seq![]
    } else {
        capped(expand_spec(flat, raw.drop_last()) + item_spec(flat, raw.last()))
    }
}

/// The lists by name in the order of their first definitions, each with the
/// items of its last.
pub open spec fn defined(lists: Seq<(Seq<char>, Seq<Seq<char>>)>) -> Seq<(Seq<char>, Seq<Seq<char>>)>
    decreases lists.len(),
{
    if lists.len() == 0 {
        seq![]
    } else {
        upserted(defined(lists.drop_last()), lists.last().0, lists.last().1)
    }
}

/// For each of [`defined`]'s lists, how many of them were first defined before
/// its last definition: Falco's index below its visibility.
pub open spec fn seen(lists: Seq<(Seq<char>, Seq<Seq<char>>)>) -> Seq<int>
    decreases lists.len(),
{
    if lists.len() == 0 {
        seq![]
    } else {
        let held = defined(lists.drop_last());
        let before = seen(lists.drop_last());
        let at = index_of(held.map_values(|e: (Seq<char>, Seq<Seq<char>>)| e.0), lists.last().0);
        if at >= 0 {
            before.update(at, held.len() as int)
        } else {
            before.push(held.len() as int)
        }
    }
}

/// Falco's `compile_list_infos` over lists in block order: each list's items
/// expanded once against the lists below its visibility, as they are written.
pub open spec fn flatten_spec(lists: Seq<(Seq<char>, Seq<Seq<char>>)>) -> Seq<
    (Seq<char>, Seq<Seq<char>>),
> {
    let held = defined(lists);
    Seq::new(
        held.len(),
        |k: int| (held[k].0, expand_spec(held.take(seen(lists)[k]), held[k].1)),
    )
}

/// Values, as text (`None` for a list or a mapping).
pub open spec fn values_view(values: Seq<Option<String>>) -> Seq<Option<Seq<char>>> {
    values.map_values(
        |value: Option<String>|
            match value {
                Some(text) => Some(text@),
                None => None,
            },
    )
}

/// One `resolve_list` pass over a value list: each member equal to `name`
/// replaced by `items`, every other kept.
pub open spec fn pass_spec(
    values: Seq<Option<Seq<char>>>,
    name: Seq<char>,
    items: Seq<Seq<char>>,
) -> Seq<Option<Seq<char>>>
    decreases values.len(),
{
    if values.len() == 0 {
        seq![]
    } else {
        pass_spec(values.drop_last(), name, items) + if values.last() == Some(name) {
            items.map_values(|item: Seq<char>| Some(item))
        } else {
            seq![values.last()]
        }
    }
}

/// The passes of the first `n` lists, each result truncated at
/// [`EXPANSION_LIMIT`].
pub open spec fn passes_spec(
    lists: Seq<(Seq<char>, Seq<Seq<char>>)>,
    values: Seq<Option<Seq<char>>>,
) -> Seq<Option<Seq<char>>>
    decreases lists.len(),
{
    if lists.len() == 0 {
        values
    } else {
        capped(pass_spec(passes_spec(lists.drop_last(), values), lists.last().0, written(lists.last().1)))
    }
}

/// A pass over one more member.
proof fn lemma_pass_push(
    values: Seq<Option<Seq<char>>>,
    value: Option<Seq<char>>,
    name: Seq<char>,
    items: Seq<Seq<char>>,
)
    ensures
        pass_spec(values.push(value), name, items) == pass_spec(values, name, items) + if value
            == Some(name) {
            items.map_values(|item: Seq<char>| Some(item))
        } else {
            seq![value]
        },
{
    assert(values.push(value).drop_last() =~= values);
}

/// A sequence capped below [`EXPANSION_LIMIT`] is the whole sequence.
proof fn lemma_capped_short<A>(s: Seq<A>)
    requires
        capped(s).len() < EXPANSION_LIMIT,
    ensures
        capped(s) == s,
{
}

/// A sequence that already reaches [`EXPANSION_LIMIT`] capped, whatever
/// follows it.
proof fn lemma_capped_full<A>(a: Seq<A>, b: Seq<A>)
    requires
        a.len() >= EXPANSION_LIMIT,
    ensures
        capped(a + b) == capped(a),
{
    assert((a + b).take(EXPANSION_LIMIT as int) =~= a.take(EXPANSION_LIMIT as int));
}

/* Falco's `resolve_list`, over characters: what `resolve_list` here and
   `opentide-falco`'s expansion are proved against. */

/// `resolve_list`'s blanks.
pub open spec fn blank_char(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\n' || c == '\r'
}

/// `resolve_list`'s delimiters: the blanks, `(`, `)`, `,` and `=`.
pub open spec fn delimiter_char(c: char) -> bool {
    blank_char(c) || c == '(' || c == ')' || c == ',' || c == '='
}

/// `n` stands in `t` at `at`.
pub open spec fn chars_at(t: Seq<char>, n: Seq<char>, at: int) -> bool {
    &&& 0 <= at
    &&& at + n.len() <= t.len()
    &&& t.subrange(at, at + n.len()) == n
}

/// The first index at or after `from` where `n` occurs in `t`: none for an
/// empty `n`.
pub open spec fn find_spec(t: Seq<char>, n: Seq<char>, from: int) -> Option<int>
    decreases t.len() - from,
{
    if n.len() == 0 || from < 0 || from + n.len() > t.len() {
        None
    } else if chars_at(t, n, from) {
        Some(from)
    } else {
        find_spec(t, n, from + 1)
    }
}

/// Whether `start..end` has a delimiter, or the text's edge, on each side.
pub open spec fn stands_alone(t: Seq<char>, start: int, end: int) -> bool {
    (start == 0 || delimiter_char(t[start - 1])) && (end >= t.len() || delimiter_char(t[end]))
}

/// `start` moved left over blanks.
pub open spec fn skip_left(t: Seq<char>, start: int) -> int
    decreases start,
{
    if 0 < start <= t.len() && blank_char(t[start - 1]) {
        skip_left(t, start - 1)
    } else {
        start
    }
}

/// `end` moved right over blanks.
pub open spec fn skip_right(t: Seq<char>, end: int) -> int
    decreases t.len() - end,
{
    if 0 <= end < t.len() && blank_char(t[end]) {
        skip_right(t, end + 1)
    } else {
        end
    }
}

/// What an occurrence at `found` replaces: its blanks, and with nothing to
/// write one comma beside it, the left one first.
pub open spec fn bounds(t: Seq<char>, found: int, len: int, empty: bool) -> (int, int) {
    let start = skip_left(t, found);
    let end = skip_right(t, found + len);
    if empty && start > 0 && t[start - 1] == ',' {
        (start - 1, end)
    } else if empty && end < t.len() && t[end] == ',' {
        (start, end + 1)
    } else {
        (start, end)
    }
}

/// `start..end` replaced by `" " + sub + " "`, no leading blank at the
/// start of the text.
pub open spec fn replaced(t: Seq<char>, start: int, end: int, sub: Seq<char>) -> Seq<char> {
    written_at(t.take(start), sub) + t.skip(end)
}

/// `kept`, and after it what a replacement writes.
pub open spec fn written_at(kept: Seq<char>, sub: Seq<char>) -> Seq<char> {
    (if kept.len() > 0 {
        kept.push(' ')
    } else {
        Seq::empty()
    }) + sub + seq![' ']
}

/// What is left to search: none past the end.
pub open spec fn left_to_search(t: Seq<char>, from: int) -> int {
    if from <= t.len() {
        t.len() - from
    } else {
        0
    }
}

/// Falco's loop from `from` on.
pub open spec fn resolve_from(t: Seq<char>, n: Seq<char>, sub: Seq<char>, from: int) -> Seq<char>
    decreases left_to_search(t, from),
    via resolve_from_decreases
{
    match find_spec(t, n, from) {
        None => t,
        Some(found) => if stands_alone(t, found, found + n.len()) {
            let (start, end) = bounds(t, found, n.len() as int, sub.len() == 0);
            resolve_from(replaced(t, start, end, sub), n, sub, start + sub.len() + 2)
        } else {
            resolve_from(t, n, sub, found + 1)
        },
    }
}

/// Falco's `resolve_list` of `t`, with `sub` what it writes for the name.
pub open spec fn resolve(t: Seq<char>, n: Seq<char>, sub: Seq<char>) -> Seq<char> {
    resolve_from(t, n, sub, 0)
}

/// Falco's `quote_item`: double-quoted when it holds a space and is not
/// quoted already.
pub open spec fn quote(item: Seq<char>) -> Seq<char> {
    if item.contains(' ') && !(item.len() > 0 && (item[0] == '"' || item[0] == '\'')) {
        seq!['"'] + item + seq!['"']
    } else {
        item
    }
}

/// The items from the first that is not empty.
pub open spec fn written(items: Seq<Seq<char>>) -> Seq<Seq<char>>
    decreases items.len(),
{
    if items.len() > 0 && items[0].len() == 0 {
        written(items.drop_first())
    } else {
        items
    }
}

/// The items quoted and joined with `", "`.
pub open spec fn joined(items: Seq<Seq<char>>) -> Seq<char>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else if items.len() == 1 {
        quote(items[0])
    } else {
        joined(items.drop_last()) + seq![',', ' '] + quote(items.last())
    }
}

/// What Falco writes for a list's name ([`substitute`]).
pub open spec fn substitute_spec(items: Seq<Seq<char>>) -> Seq<char> {
    joined(written(items))
}

/* One pass: the text before an occurrence is in its final form. */

/// `out` without the blanks at its end.
pub open spec fn trimmed(out: Seq<char>) -> Seq<char> {
    out.take(skip_left(out, out.len() as int))
}

/// Whether the comma at the end of `out`'s text goes with a name.
pub open spec fn comma_before(out: Seq<char>, empty: bool) -> bool {
    empty && trimmed(out).len() > 0 && trimmed(out).last() == ','
}

/// What stays of `out`, the text before an occurrence that is replaced.
pub open spec fn kept_before(out: Seq<char>, empty: bool) -> Seq<char> {
    if comma_before(out, empty) {
        trimmed(out).drop_last()
    } else {
        trimmed(out)
    }
}

/// Where the text goes on behind an occurrence in `t` that ends at `end`.
pub open spec fn behind(out: Seq<char>, t: Seq<char>, end: int, empty: bool) -> int {
    let e = skip_right(t, end);
    if empty && !comma_before(out, empty) && e < t.len() && t[e] == ',' {
        e + 1
    } else {
        e
    }
}

pub proof fn lemma_find(t: Seq<char>, n: Seq<char>, from: int)
    ensures
        find_spec(t, n, from) matches Some(f) ==> n.len() > 0 && 0 <= from <= f && f + n.len()
            <= t.len() && chars_at(t, n, f),
    decreases t.len() - from,
{
    if !(n.len() == 0 || from < 0 || from + n.len() > t.len()) && !chars_at(t, n, from) {
        lemma_find(t, n, from + 1);
    }
}

pub proof fn lemma_skip_left(t: Seq<char>, start: int)
    requires
        0 <= start <= t.len(),
    ensures
        0 <= skip_left(t, start) <= start,
    decreases start,
{
    if 0 < start && blank_char(t[start - 1]) {
        lemma_skip_left(t, start - 1);
    }
}

pub proof fn lemma_skip_right(t: Seq<char>, end: int)
    requires
        0 <= end <= t.len(),
    ensures
        end <= skip_right(t, end) <= t.len(),
    decreases t.len() - end,
{
    if end < t.len() && blank_char(t[end]) {
        lemma_skip_right(t, end + 1);
    }
}

pub proof fn lemma_bounds(t: Seq<char>, found: int, len: int, empty: bool)
    requires
        0 <= found,
        0 < len,
        found + len <= t.len(),
    ensures
        0 <= bounds(t, found, len, empty).0 <= found,
        found + len <= bounds(t, found, len, empty).1 <= t.len(),
{
    lemma_skip_left(t, found);
    lemma_skip_right(t, found + len);
}

#[via_fn]
proof fn resolve_from_decreases(t: Seq<char>, n: Seq<char>, sub: Seq<char>, from: int) {
    lemma_find(t, n, from);
    if let Some(found) = find_spec(t, n, from) {
        if stands_alone(t, found, found + n.len()) {
            let (start, end) = bounds(t, found, n.len() as int, sub.len() == 0);
            lemma_bounds(t, found, n.len() as int, sub.len() == 0);
            let r = replaced(t, start, end, sub);
            assert(r.len() == (if start > 0 { start + 1 } else { 0 }) + sub.len() + 1 + t.len() - end);
        }
    }
}

/// With no occurrence left the text stays.
pub proof fn lemma_resolve_none(t: Seq<char>, n: Seq<char>, sub: Seq<char>, from: int)
    requires
        find_spec(t, n, from) is None,
    ensures
        resolve_from(t, n, sub, from) == t,
{
}

/// The search behind what one pass has written is the search in the rest of
/// the text.
pub proof fn lemma_find_behind(out: Seq<char>, t: Seq<char>, n: Seq<char>, copied: int, from: int)
    requires
        0 <= copied <= t.len(),
        copied <= from,
    ensures
        find_spec(out + t.skip(copied), n, out.len() + from - copied) == match find_spec(t, n, from) {
            Some(f) => Some(out.len() + f - copied),
            None => None::<int>,
        },
    decreases t.len() - from,
{
    let u = out + t.skip(copied);
    let at = out.len() + from - copied;
    assert(u.len() == out.len() + t.len() - copied);
    if !(n.len() == 0 || from + n.len() > t.len()) {
        assert(u.subrange(at, at + n.len()) =~= t.subrange(from, from + n.len()));
        if !chars_at(t, n, from) {
            lemma_find_behind(out, t, n, copied, from + 1);
        }
    }
}

/// Copying a part of the rest into what is written changes nothing.
pub proof fn lemma_copied(out: Seq<char>, t: Seq<char>, copied: int, to: int)
    requires
        0 <= copied <= to <= t.len(),
    ensures
        (out + t.subrange(copied, to)) + t.skip(to) == out + t.skip(copied),
{
    assert((out + t.subrange(copied, to)) + t.skip(to) =~= out + t.skip(copied));
}

/// One occurrence of one pass is one step of Falco's loop: `out` is written,
/// and the rest of `t` begins at the name, at `found`.
pub proof fn lemma_step(
    out: Seq<char>,
    t: Seq<char>,
    found: int,
    n: Seq<char>,
    sub: Seq<char>,
    from: int,
)
    requires
        0 <= found,
        0 < n.len(),
        found + n.len() <= t.len(),
        find_spec(out + t.skip(found), n, from) == Some(out.len() as int),
    ensures
        ({
            let u = out + t.skip(found);
            let at = out.len() as int;
            let end = found + n.len();
            let alone = (out.len() == 0 || delimiter_char(out.last())) && (end >= t.len()
                || delimiter_char(t[end]));
            let kept = kept_before(out, sub.len() == 0);
            let stop = behind(out, t, end, sub.len() == 0);
            let now = written_at(kept, sub);
            &&& stands_alone(u, at, at + n.len()) == alone
            &&& alone ==> {
                let (first, last) = bounds(u, at, n.len() as int, sub.len() == 0);
                &&& replaced(u, first, last, sub) == now + t.skip(stop)
                &&& written_at(u.take(first), sub) == now
                &&& first + sub.len() + 2 == now.len() + if kept.len() > 0 { 0int } else { 1int }
            }
            &&& alone ==> end <= stop <= t.len() && resolve_from(u, n, sub, from) == resolve_from(
                now + t.skip(stop),
                n,
                sub,
                now.len() + if kept.len() > 0 { 0int } else { 1int },
            )
            &&& !alone ==> resolve_from(u, n, sub, from) == resolve_from(u, n, sub, at + 1)
        }),
{
    let u = out + t.skip(found);
    let at = out.len() as int;
    let end = found + n.len();
    let empty = sub.len() == 0;
    let alone = (out.len() == 0 || delimiter_char(out.last())) && (end >= t.len() || delimiter_char(
        t[end],
    ));
    assert(u.len() == at + t.len() - found);
    if end < t.len() {
        assert(u[at + n.len()] == t[end]);
    }
    assert(stands_alone(u, at, at + n.len()) == alone);
    if alone {
        assert(u.take(at) =~= out);
        lemma_skip_left_prefix(u, out, at);
        lemma_skip_left(out, at);
        lemma_skip_right_behind(out, t, found, end);
        lemma_skip_right(t, end);
        let start = skip_left(u, at);
        let e = skip_right(u, at + n.len());
        let te = skip_right(t, end);
        assert(e == at + te - found);
        let kept = kept_before(out, empty);
        let stop = behind(out, t, end, empty);
        assert(trimmed(out) == out.take(start));
        if start > 0 {
            assert(u[start - 1] == trimmed(out).last());
        }
        if te < t.len() {
            assert(u[e] == t[te]);
        }
        let (s, f) = bounds(u, at, n.len() as int, empty);
        assert(kept =~= u.take(s));
        assert(f == at + stop - found);
        assert(u.skip(f) =~= t.skip(stop));
        let now = written_at(kept, sub);
        assert(replaced(u, s, f, sub) == now + t.skip(stop));
        assert(now.len() == (if s > 0 { s + 1 } else { 0int }) + sub.len() + 1);
    }
}

/// Blanks before a place are read in what is before it.
proof fn lemma_skip_left_prefix(u: Seq<char>, out: Seq<char>, start: int)
    requires
        0 <= start <= out.len(),
        out.len() <= u.len(),
        u.take(out.len() as int) == out,
    ensures
        skip_left(u, start) == skip_left(out, start),
    decreases start,
{
    if 0 < start {
        assert(u[start - 1] == u.take(out.len() as int)[start - 1]);
        if blank_char(out[start - 1]) {
            lemma_skip_left_prefix(u, out, start - 1);
        }
    }
}

/// Blanks after a place of the rest are the text's.
proof fn lemma_skip_right_behind(out: Seq<char>, t: Seq<char>, copied: int, end: int)
    requires
        0 <= copied <= end <= t.len(),
    ensures
        skip_right(out + t.skip(copied), out.len() + end - copied) == out.len() + skip_right(t, end)
            - copied,
    decreases t.len() - end,
{
    let u = out + t.skip(copied);
    if end < t.len() {
        assert(u[out.len() + end - copied] == t[end]);
        if blank_char(t[end]) {
            lemma_skip_right_behind(out, t, copied, end + 1);
        }
    }
}

} // verus!

/// The first block list whose name occurs inside `text` between delimiters,
/// but is not all of it: a value that embeds a list name, which Falco would
/// expand inside the value.
pub fn list_inside<'a>(flat_lists: &'a [(String, Vec<String>)], text: &str) -> Option<&'a str> {
    flat_lists
        .iter()
        .map(|(name, _)| name.as_str())
        .find(|name| text != *name && occurs(text, name))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn items(values: &[&str]) -> Vec<String> {
        values.iter().map(|value| (*value).to_owned()).collect()
    }

    /// The expected texts are the expansion Falco's `resolve_list` performs
    /// (each list name between delimiters replaced by its items, quoted where
    /// they hold a blank); they follow that description and were not
    /// recorded by running Falco.
    #[test]
    fn resolve_list_follows_falco() {
        assert_eq!(
            resolve_list("proc.name in (shells)", "shells", &items(&["bash", "sh"])),
            "proc.name in ( bash, sh )"
        );
        assert_eq!(
            resolve_list("shells", "shells", &items(&["a b"])),
            "\"a b\" "
        );
        // Not between delimiters: kept.
        assert_eq!(
            resolve_list("my_shells.x = 1", "shells", &items(&["bash"])),
            "my_shells.x = 1"
        );
        // An empty list removes a comma beside it, the left one first.
        assert_eq!(
            resolve_list("x in (a, shells)", "shells", &[]),
            "x in (a  )"
        );
        // `=` is a delimiter; an empty list with no comma to its left removes
        // the one to its right; an item already in quotes is kept as written,
        // space and all.
        assert_eq!(
            resolve_list("x=shells", "shells", &items(&["bash", "sh"])),
            "x= bash, sh "
        );
        assert_eq!(
            resolve_list("x in (shells, a)", "shells", &[]),
            "x in (   a)"
        );
        assert_eq!(
            resolve_list("x in (shells)", "shells", &items(&["\"a b\"", "'c d'"])),
            "x in ( \"a b\", 'c d' )"
        );
        // `, ` comes before an item only once something is written, so the
        // empty items at the start leave nothing (Falco 0.45.2 compiles
        // `['', 'bash']` to `bash` and refuses `['a', '', 'b']`).
        for (list, written) in [
            (&["", "bash"][..], "x in ( bash )"),
            (&["", "", "bash"], "x in ( bash )"),
            (&["a", "", "b"], "x in ( a, , b )"),
            (&["", "a b"], "x in ( \"a b\" )"),
            (&["", ""], "x in (  )"),
            (&[], "x in (  )"),
        ] {
            assert_eq!(
                resolve_list("x in (shells)", "shells", &items(list)),
                written,
                "{list:?}"
            );
        }
        assert!(occurs("run shells", "shells"));
        assert!(!occurs("run_shells", "shells"));
        assert!(!occurs("", "shells"));
    }

    #[test]
    fn lists_flatten_and_values_pass_in_block_order() {
        let lists = vec![
            ("l0".to_owned(), items(&["a"])),
            ("l1".to_owned(), items(&["x l0"])),
            ("l2".to_owned(), items(&["l1", "l0", "y"])),
        ];
        let flat = flatten_lists(&lists);
        assert_eq!(flat[2].1, items(&["x l0", "a", "y"]));
        let passed = value_passes(
            &flat,
            vec![Some("l2".to_owned()), None, Some("l1".to_owned())],
        );
        assert_eq!(
            passed,
            [Some("x l0"), Some("a"), Some("y"), None, Some("x l0")]
                .map(|value| value.map(str::to_owned))
        );
        assert_eq!(list_inside(&flat, "x l0"), Some("l0"));
        assert_eq!(
            list_inside(&flat, "l0"),
            None,
            "all of it is a list, not inside one"
        );
    }

    /// Falco 0.45.2 inlines one level: in a chain of three lists the last one
    /// keeps the innermost name. A list defined again keeps its place and sees
    /// the lists before its last definition.
    #[test]
    fn lists_flatten_one_level() {
        let list = |name: &str, values: &[&str]| (name.to_owned(), items(values));
        assert_eq!(
            flatten_lists(&[
                list("l1", &["a"]),
                list("l2", &["l1", "b"]),
                list("l3", &["l2", "c"]),
            ]),
            [
                list("l1", &["a"]),
                list("l2", &["a", "b"]),
                list("l3", &["l1", "b", "c"]),
            ]
        );
        assert_eq!(
            flatten_lists(&[list("a", &["x"]), list("b", &["y"]), list("a", &["b", "z"])]),
            [list("a", &["y", "z"]), list("b", &["y"])]
        );
        assert_eq!(
            value_passes(&[list("l", &["", "a"])], vec![Some("l".to_owned())]),
            [Some("a".to_owned())]
        );
    }

    #[test]
    fn operators_and_modifiers() {
        assert!(is_modified_operator("= oneof"));
        assert!(is_modified_operator("contains allof"));
        assert!(!is_modified_operator("in oneof"), "in takes no modifier");
        assert!(
            !is_modified_operator("=  oneof"),
            "split at the first space"
        );
        assert!(is_exception_operator("pmatch"));
        assert!(is_exception_operator("startswith anyof"));
        assert!(!is_exception_operator("like"));
        assert!(is_list_comparison("intersects"));
        assert!(is_list_comparison("glob oneof"));
        assert!(!is_list_comparison("="));
        assert_eq!(normalize_comp(" \tin\r\n"), "in");
        assert_eq!(normalize_comp("\u{a0}in"), "\u{a0}in", "ASCII blanks only");
    }

    #[test]
    fn names_priorities_and_sources() {
        for name in ["m1", "_x", "shell_binaries", "Contains"] {
            assert!(definition_name_ok(name), "{name}");
        }
        for name in [
            "", "1m", "a-b", "and", "val", "contains", "pmatch", "exists", "é",
        ] {
            assert!(!definition_name_ok(name), "{name}");
        }
        assert!(priority_ok(" Warning "));
        assert!(priority_ok("INFO"));
        assert!(!priority_ok("warn"));
        assert!(source_ok("k8s_audit"));
        for source in ["", "1abc", "Syscall", "aws-cloudtrail"] {
            assert!(!source_ok(source), "{source}");
        }
        assert!(is_blank(" \u{2028}\t\r\n"));
        assert!(!is_blank("\u{1c}"));
        assert!(!is_blank(" x "));
    }
}
