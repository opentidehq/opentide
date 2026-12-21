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
//! unique; [`flatten_lists`] is Falco's `compile_list_infos` over the block's
//! lists (`flatten_spec`: an item is expanded exactly when it names a list
//! flattened before it), its names unique and every list at most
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
fn blank(ch: char) -> bool {
    BLANKS.contains(&ch)
}

/// `resolve_list`'s delimiters: the blanks, `(`, `)`, `,` and `=`.
fn delimiter(ch: char) -> bool {
    blank(ch) || matches!(ch, '(' | ')' | ',' | '=')
}

/// The first index at or after `from` where `name` occurs in `text`.
fn find(text: &[char], name: &[char], from: usize) -> Option<usize> {
    if name.is_empty() || from > text.len() {
        return None;
    }
    (from..=text.len().saturating_sub(name.len()))
        .find(|&at| at + name.len() <= text.len() && text[at..at + name.len()] == *name)
}

/// Whether `name` at `start..end` has a delimiter (or the text's edge) on
/// each side.
fn delimited(text: &[char], start: usize, end: usize) -> bool {
    (start == 0 || delimiter(text[start - 1])) && (end >= text.len() || delimiter(text[end]))
}

/// Falco's `quote_item`: double-quoted when it holds a space and is not
/// quoted already.
fn quote_item(item: &str) -> String {
    if item.contains(' ') && !item.starts_with(['"', '\'']) {
        format!("\"{item}\"")
    } else {
        item.to_owned()
    }
}

/// Falco's `resolve_list`: `name` replaced by `items` in `condition`, where it
/// occurs between delimiters. The blanks around an occurrence are consumed
/// and it becomes `" " + items + " "` (no leading blank at the start of the
/// text); an empty list removes one comma beside it, the left one first.
pub fn resolve_list(condition: &str, name: &str, items: &[String]) -> String {
    let name: Vec<char> = name.chars().collect();
    let mut text: Vec<char> = condition.chars().collect();
    let substitute: Vec<char> = items
        .iter()
        .map(|item| quote_item(item))
        .collect::<Vec<_>>()
        .join(", ")
        .chars()
        .collect();
    let mut next = find(&text, &name, 0);
    while let Some(found) = next {
        let mut start = found;
        let mut end = start + name.len();
        if delimited(&text, start, end) {
            while start > 0 && blank(text[start - 1]) {
                start -= 1;
            }
            while end < text.len() && blank(text[end]) {
                end += 1;
            }
            if substitute.is_empty() {
                if start > 0 && text[start - 1] == ',' {
                    start -= 1;
                } else if end < text.len() && text[end] == ',' {
                    end += 1;
                }
            }
            let mut replaced = Vec::with_capacity(text.len() + substitute.len() + 2);
            if start > 0 {
                replaced.extend_from_slice(&text[..start]);
                replaced.push(' ');
            }
            replaced.extend_from_slice(&substitute);
            replaced.push(' ');
            if end <= text.len() {
                replaced.extend_from_slice(&text[end..]);
            }
            text = replaced;
            start += substitute.len() + 1;
        }
        next = find(&text, &name, start + 1);
    }
    text.into_iter().collect()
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
/// block whose lists name earlier lists over and over grows exponentially.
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

/// `raw` expanded against the lists flattened before it.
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

/// Falco's `compile_list_infos` over a block's lists, in block order: an
/// item naming an earlier block list is that list's items. A later list of
/// the same name replaces the earlier one in place.
///
/// Proved: the result is `flatten_spec` of the lists (an item is expanded
/// exactly when it names a list flattened before it, as Falco orders them),
/// its names are unique, and every list holds at most [`EXPANSION_LIMIT`]
/// items.
#[verus_spec(flat =>
    ensures
        lists_view(flat@) == flatten_spec(lists_view(lists@)),
        unique(names(flat@)),
        forall|i: int| 0 <= i < flat.len() ==> (#[trigger] flat@[i]).1.len() <= EXPANSION_LIMIT,
)]
pub fn flatten_lists(lists: &[(String, Vec<String>)]) -> Vec<(String, Vec<String>)> {
    let mut flat: Vec<(String, Vec<String>)> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= lists.len(),
            lists_view(flat@) == flatten_spec(lists_view(lists@).take(k as int)),
            unique(names(flat@)),
            forall|i: int| 0 <= i < flat.len() ==> (#[trigger] flat@[i]).1.len() <= EXPANSION_LIMIT,
        decreases lists.len() - k,
    ))]
    while k < lists.len() {
        let (name, raw) = &lists[k];
        let items = expand(flat.as_slice(), raw.as_slice());
        proof_decl! { let ghost before = flat@; }
        proof_decl! { let ghost items_view = texts(items@); }
        upsert(&mut flat, name.as_str(), items);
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
                assert(lists_view(flat@) =~= view.update(at, (name@, items_view)));
            } else {
                assert(flat@.len() == before.len() + 1);
                assert forall|i: int| 0 <= i < before.len() implies #[trigger] flat@[i] == before[i] by {
                    assert(flat@.drop_last()[i] == flat@[i]);
                }
                assert(lists_view(flat@) =~= view.push((name@, items_view)));
            }
            assert forall|i: int| 0 <= i < flat.len() implies (#[trigger] flat@[i]).1.len()
                <= EXPANSION_LIMIT by {
                if at >= 0 && i != at {
                    assert(flat@[i] == before[i]);
                } else if at < 0 && i < before.len() {
                    assert(flat@[i] == before[i]);
                }
            }
        }
        k += 1;
    }
    proof! {
        assert(lists_view(lists@).take(lists.len() as int) =~= lists_view(lists@));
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
/// items. Each member is its text, or `None` for a
/// list or a mapping, which no pass replaces.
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
        out = pass(out, name.as_str(), items.as_slice());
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

/// What a list item stands for once the lists before it are flattened: the
/// items of the flattened list it names, or itself.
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

/// A list's items expanded against the lists flattened before it, in order,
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

/// Falco's `compile_list_infos` over lists in block order: each list's items
/// expanded against the lists before it, then written under its name.
pub open spec fn flatten_spec(lists: Seq<(Seq<char>, Seq<Seq<char>>)>) -> Seq<
    (Seq<char>, Seq<Seq<char>>),
>
    decreases lists.len(),
{
    if lists.len() == 0 {
        seq![]
    } else {
        let flat = flatten_spec(lists.drop_last());
        upserted(flat, lists.last().0, expand_spec(flat, lists.last().1))
    }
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
        capped(pass_spec(passes_spec(lists.drop_last(), values), lists.last().0, lists.last().1))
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
