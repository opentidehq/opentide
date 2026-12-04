//! Falco's rule loader, as far as a condition shows it: a list's items
//! expanded as text before the parse (`resolve_list`, Falco's
//! `rule_loader_compiler.cpp`), with every byte's place in the text before it,
//! and the identifiers and positions where a list or macro name stands. A
//! domain module of ADR 0017: it holds what the loader knows, and `check.rs`
//! runs it.

use crate::{Catalog, Context, cut, expr};
use std::collections::BTreeMap;

/// The placeholder for the tuned rule's condition a tuning is appended to.
pub(crate) const TUNED: &str = "tuned_rule_condition";

/// Text after Falco's list expansion, with every byte's offset in the text
/// before it (`map`) and the end of the source a byte stands for (`map_end`).
pub(crate) struct Expanded {
    pub(crate) text: String,
    map: Vec<usize>,
    map_end: Vec<usize>,
    /// The lists whose names the text held, by their place in Falco's
    /// load order: those resolved.
    resolved: Vec<usize>,
}

impl Expanded {
    pub(crate) fn new(text: &str) -> Self {
        Expanded {
            text: text.to_string(),
            map: (0..text.len()).collect(),
            map_end: (1..=text.len()).collect(),
            resolved: Vec::new(),
        }
    }

    /// The span of the original text a span of this one stands for.
    pub(crate) fn original(&self, span: expr::Span) -> (usize, usize) {
        let len = self.text.len();
        let at = |i: usize| {
            if i < len {
                self.map[i]
            } else {
                self.map.last().map_or(0, |m| m + 1)
            }
        };
        let start = at(span.start.min(len));
        let end = if span.end > span.start && span.end <= len {
            self.map_end[span.end - 1]
        } else {
            start
        };
        (start, end.max(start))
    }
}

/// Falco's `quote_item`.
pub(crate) fn quote_item(item: &str) -> String {
    if item.contains(' ') && !item.starts_with('"') && !item.starts_with('\'') {
        format!("\"{item}\"")
    } else {
        item.to_string()
    }
}

/// Falco's `resolve_list` (`rule_loader_compiler.cpp`): every occurrence of
/// the list's name between delimiters becomes its items, quoted, comma-joined.
pub(crate) fn resolve_list(t: &mut Expanded, name: &str, items: &[String]) {
    const BLANKS: &[u8] = b" \t\n\r";
    const DELIMS: &[u8] = b" \t\n\r(),=";
    if name.is_empty() {
        return;
    }
    let mut start = t.text.find(name);
    while let Some(found) = start {
        let mut s = found;
        let mut e = s + name.len();
        let b = t.text.as_bytes();
        let mut next = found + 1;
        if (s == 0 || DELIMS.contains(&b[s - 1])) && (e >= b.len() || DELIMS.contains(&b[e])) {
            let origin = (t.map[s], t.map_end[e - 1]);
            while s > 0 && BLANKS.contains(&b[s - 1]) {
                s -= 1;
            }
            while e < b.len() && BLANKS.contains(&b[e]) {
                e += 1;
            }
            let sub = items
                .iter()
                .map(|i| quote_item(i))
                .collect::<Vec<_>>()
                .join(", ");
            if sub.is_empty() {
                if s > 0 && b[s - 1] == b',' {
                    s -= 1;
                } else if e < b.len() && b[e] == b',' {
                    e += 1;
                }
            }
            // `s` and `e` start as a match's bounds and move over ASCII
            // blanks and commas: char boundaries.
            let mut text = String::new();
            let mut map = Vec::new();
            let mut map_end = Vec::new();
            text.push_str(cut(&t.text, 0, s));
            map.extend_from_slice(&t.map[..s]);
            map_end.extend_from_slice(&t.map_end[..s]);
            if s > 0 {
                text.push(' ');
                map.push(origin.0);
                // Never behind the byte before it: in a list's items, that
                // byte stands in the list's name too.
                map_end.push(origin.0.max(t.map_end[s - 1]));
            }
            let inserted = sub.len() + 1;
            text.push_str(&sub);
            text.push(' ');
            map.extend(std::iter::repeat_n(origin.0, inserted));
            map_end.extend(std::iter::repeat_n(origin.1, inserted));
            text.push_str(cut(&t.text, e, t.text.len()));
            map.extend_from_slice(&t.map[e..]);
            map_end.extend_from_slice(&t.map_end[e..]);
            t.text = text;
            t.map = map;
            t.map_end = map_end;
            // libs: `start += sub.length() + 1`, then searches from `start + 1`.
            next = s + sub.len() + 1 + 1;
        }
        // `next` may fall inside a character (after a list at the start of
        // the text, or past a name's multi-byte first character): Falco
        // searches bytes from there, which finds what starts at the next
        // character.
        let next = t.text.ceil_char_boundary(next);
        start = t
            .text
            .get(next..)
            .and_then(|rest| rest.find(name))
            .map(|i| i + next);
    }
}

/// The lists Falco would expand, items expanded through other lists, the
/// block's after the default rules' (a later definition replaces). Without
/// lists of the block's own they are the default rules' alone, expanded once
/// per process; with them, the last block's are kept per thread. Expanding
/// every default list for each condition was most of its analysis.
fn lists_in_order(ctx: &Context) -> std::sync::Arc<Lists> {
    static DEFAULTS: std::sync::OnceLock<std::sync::Arc<Lists>> = std::sync::OnceLock::new();
    type Last = Option<(
        BTreeMap<String, Vec<String>>,
        Vec<String>,
        std::sync::Arc<Lists>,
    )>;
    thread_local! {
        /// The last block's lists and their order, and what they expand to:
        /// a block's conditions, exceptions and tunings expand them in turn.
        static LAST: std::cell::RefCell<Last> = const { std::cell::RefCell::new(None) };
    }
    if ctx.lists.is_empty() {
        return std::sync::Arc::clone(
            DEFAULTS.get_or_init(|| std::sync::Arc::new(expand_lists_in_order(ctx))),
        );
    }
    if let Some(hit) = LAST.with(|last| {
        last.borrow()
            .as_ref()
            .filter(|(lists, order, _)| *lists == ctx.lists && *order == ctx.list_order)
            .map(|(_, _, expanded)| std::sync::Arc::clone(expanded))
    }) {
        return hit;
    }
    let expanded = std::sync::Arc::new(expand_lists_in_order(ctx));
    LAST.with(|last| {
        *last.borrow_mut() = Some((
            ctx.lists.clone(),
            ctx.list_order.clone(),
            std::sync::Arc::clone(&expanded),
        ));
    });
    expanded
}

/// Each list's name and items, in Falco's load order; beside each, the
/// values libsinsp reads its items as where they stand in for its name among
/// a list's items, unless they name a list expanded after it
/// ([`expand_in_ast`]).
struct Lists {
    order: Vec<(String, Vec<String>)>,
    /// Worked out the first time the list's name is resolved in a text.
    read: Vec<std::sync::OnceLock<Option<Vec<String>>>>,
}

impl std::ops::Deref for Lists {
    type Target = [(String, Vec<String>)];
    fn deref(&self) -> &Self::Target {
        &self.order
    }
}

impl Lists {
    fn new(order: Vec<(String, Vec<String>)>) -> Self {
        let read = order.iter().map(|_| std::sync::OnceLock::new()).collect();
        Lists { order, read }
    }

    /// The values libsinsp reads list `i`'s items as, where they stand in
    /// for its name among a list's items; `None` where one reads otherwise
    /// or names a list expanded after it.
    fn read(&self, i: usize) -> Option<&[String]> {
        let later = self.order.get(i + 1..)?;
        let (_, items) = self.order.get(i)?;
        self.read
            .get(i)?
            .get_or_init(|| {
                items
                    .iter()
                    .map(|item| {
                        let (value, bare) = read_back(item)?;
                        let named_later = if bare {
                            // A bare item holds no delimiter: it names a
                            // list when it is the name.
                            later.iter().any(|(n, _)| n == item)
                        } else {
                            later.iter().any(|(n, _)| mentions(item, n))
                        };
                        (!named_later).then_some(value)
                    })
                    .collect()
            })
            .as_deref()
    }
}

fn expand_lists_in_order(ctx: &Context) -> Lists {
    Lists::new(expand_lists_order(ctx))
}

fn expand_lists_order(ctx: &Context) -> Vec<(String, Vec<String>)> {
    // Falco's rule loader (`compile_list_infos`, then `resolve_list` in load
    // order): the default lists in their load order, then the block's in block
    // order (a block list of a default's name replaces it in place). An item
    // names a list only when that list is loaded before it; otherwise it stays
    // a literal item, so a list naming itself or a later list keeps the name.
    let catalog = Catalog::cached();
    let block_order: Vec<String> = if ctx.list_order.is_empty() {
        ctx.lists.keys().cloned().collect()
    } else {
        ctx.list_order
            .iter()
            .filter(|n| ctx.lists.contains_key(*n))
            .cloned()
            .collect()
    };
    let mut order: Vec<String> = catalog.list_order.clone();
    for name in &block_order {
        if !order.contains(name) {
            order.push(name.clone());
        }
    }
    let raw = |name: &str| -> Vec<String> {
        ctx.lists
            .get(name)
            .cloned()
            .or_else(|| catalog.lists.get(name).map(|l| l.items.clone()))
            .unwrap_or_default()
    };
    let mut flat: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut out = Vec::new();
    for name in order {
        let mut items = Vec::new();
        for item in raw(&name) {
            match flat.get(&item) {
                Some(earlier) => items.extend(earlier.iter().cloned()),
                None => items.push(item),
            }
        }
        flat.insert(name.clone(), items.clone());
        out.push((name, items));
    }
    out
}

pub(crate) fn expand_lists(text: &str, ctx: &Context) -> Expanded {
    let mut t = Expanded::new(text);
    for (i, (name, items)) in lists_in_order(ctx).iter().enumerate() {
        if t.text.contains(name.as_str()) {
            t.resolved.push(i);
            resolve_list(&mut t, name, items);
        }
    }
    t
}

/// What libsinsp reads from Falco's list expansion of `text`, read off
/// `ast`, the AST of `text` itself (#1612): the AST of the expanded text,
/// its spans in `text` (`Expanded::original` of the parse's), without a
/// second parse. `None` where the expansion does more than put a list's
/// items in place of its name among a list's items: a name that stands
/// elsewhere (in a quoted string, as a value, as a macro), an item libsinsp
/// would read back otherwise than as itself (a quote, a backslash, a space
/// that is no plain space, an empty one), or an item that names a list the
/// expansion reaches after it. The caller then parses the expanded text.
pub(crate) fn expand_in_ast(
    ast: &expr::Expr,
    text: &str,
    expanded: &Expanded,
    ctx: &Context,
) -> Option<expr::Expr> {
    let lists = lists_in_order(ctx);
    // Each name the expansion rewrites, at each place, with its items. A
    // name only the expansion wrote is an item of a list that is not
    // `in_place`.
    let mut at: BTreeMap<(usize, usize), &[String]> = BTreeMap::new();
    for &i in &expanded.resolved {
        let (name, _) = lists.get(i)?;
        if name.is_empty() {
            continue;
        }
        let places = delimited(text, name);
        if places.is_empty() {
            continue;
        }
        let items = lists.read(i)?;
        // A list with no items takes a comma with its name, which only
        // blanks may part from it.
        if items.is_empty() && !places.iter().all(|&place| comma_goes(text, place)) {
            return None;
        }
        for place in places {
            at.insert(place, items);
        }
    }
    let mut items_seen = 0;
    let expanded = put_items(ast, text, &at, &mut items_seen);
    // Every place is a list's item.
    (items_seen == at.len()).then_some(expanded)
}

/// Where `name` stands between delimiters in `text`, as `resolve_list`
/// finds it.
fn delimited(text: &str, name: &str) -> Vec<(usize, usize)> {
    const DELIMS: &[u8] = b" \t\n\r(),=";
    let b = text.as_bytes();
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(found) = text.get(from..).and_then(|rest| rest.find(name)) {
        let (s, e) = (from + found, from + found + name.len());
        if (s == 0 || DELIMS.contains(&b[s - 1])) && (e >= b.len() || DELIMS.contains(&b[e])) {
            out.push((s, e));
        }
        from = text.ceil_char_boundary(s + 1);
    }
    out
}

/// Whether `resolve_list` takes a comma away with the name at `(s, e)`, a
/// list's item, or the name is the list's only item: the blanks it reads
/// around the name, then a `,` before it or after it.
fn comma_goes(text: &str, (s, e): (usize, usize)) -> bool {
    const BLANKS: &[u8] = b" \t\n\r";
    let b = text.as_bytes();
    let before = b[..s].iter().rev().find(|c| !BLANKS.contains(c));
    let after = b[e..].iter().find(|c| !BLANKS.contains(c));
    before == Some(&b',') || after == Some(&b',') || (before == Some(&b'(') && after == Some(&b')'))
}

/// What libsinsp reads `item` as, written into a list by `quote_item`,
/// when it reads one item from it, and whether that item is a bare string:
/// a bare string, a quoted string that is the whole item (unescaped), or,
/// with a space, the item in `"` with nothing to unescape.
fn read_back(item: &str) -> Option<(String, bool)> {
    let posix = |c: char| matches!(c, ' ' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r');
    let b = item.as_bytes();
    if let Some(&q) = b.first().filter(|q| matches!(q, b'"' | b'\'')) {
        // `lex_quoted_str`: the first delimiter no backslash comes before,
        // past the opening one, closes the string; it must end the item.
        let close = (1..b.len()).find(|&k| b[k] == q && b[k - 1] != b'\\')?;
        let value = (close == b.len() - 1).then(|| expr::unescape_str(b).ok())??;
        return Some((String::from_utf8_lossy(&value).into_owned(), false));
    }
    if item.contains(' ') {
        (!item.contains(['"', '\\'])).then(|| (item.to_owned(), false))
    } else {
        (!item.is_empty() && !item.contains(|c: char| posix(c) || "()\"'=,".contains(c)))
            .then(|| (item.to_owned(), true))
    }
}

/// Whether `item`, a quoted one, written into the text (`quote_item`),
/// holds `name` between delimiters, where a later expansion finds it.
fn mentions(item: &str, name: &str) -> bool {
    !name.is_empty() && item.contains(name) && !delimited(&quote_item(item), name).is_empty()
}

/// `e` with each list item at a place of `at` replaced by that list's items,
/// each spanning the place; `seen` counts the places met.
fn put_items(
    e: &expr::Expr,
    text: &str,
    at: &BTreeMap<(usize, usize), &[String]>,
    seen: &mut usize,
) -> expr::Expr {
    use expr::Expr;
    let mut go = |c: &Expr| put_items(c, text, at, seen);
    match e {
        Expr::And(c, s) => Expr::And(c.iter().map(&mut go).collect(), *s),
        Expr::Or(c, s) => Expr::Or(c.iter().map(&mut go).collect(), *s),
        Expr::Not(c, s) => Expr::Not(Box::new(go(c)), *s),
        Expr::Binary {
            left,
            op,
            op_span,
            right,
            span,
        } => Expr::Binary {
            left: left.clone(),
            op: op.clone(),
            op_span: *op_span,
            right: Box::new(go(right)),
            span: *span,
        },
        Expr::List(values, span) if at.is_empty() => Expr::List(values.clone(), *span),
        Expr::List(values, span) => {
            let mut out = Vec::with_capacity(values.len());
            for (v, s) in values {
                match at.get(&(s.start, s.end)) {
                    Some(items) if cut(text, s.start, s.end) == v => {
                        *seen += 1;
                        out.extend(items.iter().map(|i| (i.clone(), *s)));
                    }
                    _ => out.push((v.clone(), *s)),
                }
            }
            Expr::List(out, *span)
        }
        other => other.clone(),
    }
}

/// Length of a leading `and` / `or` (after blanks) that a tuning starts with.
pub(crate) fn leading_bool_op(text: &str) -> Option<(usize, usize)> {
    let rest = text.trim_start();
    let start = text.len() - rest.len();
    for kw in ["and", "or"] {
        if let Some(after) = rest.strip_prefix(kw)
            && after.starts_with([' ', '\t', '\n', '\r', '('])
        {
            return Some((start, start + kw.len()));
        }
    }
    None
}

/// Lists used where Falco's text expansion breaks the condition: as a macro,
/// as the value of a scalar operator, or after a list operator without
/// parentheses, in `ast`, the condition before expansion.
pub(crate) fn misplaced_lists(
    ast: &expr::Expr,
    ctx: &Context,
) -> Option<Vec<(expr::Span, String)>> {
    let mut out = Vec::new();
    fn walk(e: &expr::Expr, ctx: &Context, out: &mut Vec<(expr::Span, String)>) {
        use expr::Expr;
        match e {
            Expr::And(c, _) | Expr::Or(c, _) => c.iter().for_each(|x| walk(x, ctx, out)),
            Expr::Not(c, _) => walk(c, ctx, out),
            Expr::Identifier(name, span) if ctx.is_list(name) && !ctx.is_macro(name) => out.push((
                *span,
                format!("`{name}` is a list, not a macro: use it in a value list, `in ({name})`"),
            )),
            Expr::Binary { right, .. } => {
                // A one-item list expands into a single value, which parses.
                if let Expr::Value(v, span) = &**right
                    && ctx.is_list(v)
                    && list_len(ctx, v) != 1
                {
                    out.push((
                        *span,
                        format!(
                            "`{v}` is a list: Falco expands it here into its comma-separated items, which a single value cannot hold; write `in ({v})`"
                        ),
                    ));
                }
            }
            _ => {}
        }
    }
    walk(ast, ctx, &mut out);
    (!out.is_empty()).then_some(out)
}

fn list_len(ctx: &Context, name: &str) -> usize {
    lists_in_order(ctx)
        .iter()
        .find(|(n, _)| n == name)
        .map_or(0, |(_, items)| items.len())
}

/// The bare names in check positions of *text* (the macros it uses), after the
/// context's lists are expanded as Falco does. `None` when it does not parse.
pub fn check_position_names(text: &str, ctx: &Context) -> Option<Vec<String>> {
    let expanded = expand_lists(text, ctx);
    let ast = crate::lower::parse_plain(&expanded.text).ok()?;
    let mut out = Vec::new();
    collect_identifiers(&ast, &mut out);
    Some(out.into_iter().map(|(name, _)| name).collect())
}

/// Whether *name* occurs in *text* with a `resolve_list` delimiter (the text's
/// start or end, a blank, `(`, `)`, `,`, or `=`) on each side.
pub fn occurs_delimited(text: &str, name: &str) -> bool {
    if name.is_empty() {
        return false;
    }
    let delim = |c: Option<char>| c.is_none_or(|c| " \t\n\r(),=".contains(c));
    let mut from = 0;
    // `from` is ceiled to a char boundary, and a match's bounds are ones.
    while let Some(at) = cut(text, from, text.len()).find(name) {
        let start = from + at;
        let end = start + name.len();
        if delim(cut(text, 0, start).chars().next_back())
            && delim(cut(text, end, text.len()).chars().next())
        {
            return true;
        }
        from = text.ceil_char_boundary(start + 1);
    }
    false
}

pub(crate) fn collect_identifiers(e: &expr::Expr, out: &mut Vec<(String, expr::Span)>) {
    use expr::Expr;
    match e {
        Expr::And(c, _) | Expr::Or(c, _) => c.iter().for_each(|x| collect_identifiers(x, out)),
        Expr::Not(c, _) => collect_identifiers(c, out),
        Expr::Identifier(name, span) => out.push((name.clone(), *span)),
        _ => {}
    }
}

/// A list operator's right side that is a bare name (no parentheses): after
/// list expansion it is not a known list, so libsinsp compares the name itself.
pub(crate) fn collect_list_identifiers(e: &expr::Expr, out: &mut Vec<(String, expr::Span)>) {
    use expr::Expr;
    match e {
        Expr::And(c, _) | Expr::Or(c, _) => c.iter().for_each(|x| collect_list_identifiers(x, out)),
        Expr::Not(c, _) => collect_list_identifiers(c, out),
        Expr::Binary { op, right, .. } => {
            let list_op = expr::LIST_OPERATORS.contains(&op.as_str()) || op.contains(' ');
            if list_op && let Expr::Value(v, span) = &**right {
                out.push((v.clone(), *span));
            }
        }
        _ => {}
    }
}
