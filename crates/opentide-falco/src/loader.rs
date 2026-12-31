//! Falco's rule loader, as far as a condition shows it: a list's items
//! expanded as text before the parse (`resolve_list`, Falco's
//! `rule_loader_compiler.cpp`), with every byte's place in the text before it,
//! and the identifiers and positions where a list or macro name stands. A
//! domain module of ADR 0017: it holds what the loader knows, and `check.rs`
//! runs it.

#[cfg(verus_keep_ghost)]
use crate::utf8::*;
use crate::{Catalog, Context, cut, expr};
pub(crate) use opentide_core::falco::quote_item;
use opentide_core::falco::substitute;
#[cfg(verus_keep_ghost)]
use opentide_core::falco::{
    behind, blank_char, bounds, chars_at, delimiter_char, find_spec, kept_before, left_to_search,
    lemma_bounds, lemma_copied, lemma_find, lemma_find_behind, lemma_resolve_none,
    lemma_skip_right, lemma_step, replaced, resolve, resolve_from, skip_left, skip_right,
    stands_alone, substitute_spec, texts, trimmed, written_at,
};
use std::collections::BTreeMap;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_scalar, encode_utf8, encode_utf8_concat, encode_utf8_decode_utf8, encode_utf8_push,
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq,
};

/// The placeholder for the tuned rule's condition a tuning is appended to.
pub(crate) const TUNED: &str = crate::TUNED_RULE;

// Falco sets no limit on what its lists expand to. These are opentide's: a
// list that names a later list twice doubles the text at each such list.

/// How long opentide makes a condition by expanding its lists, and how many
/// bytes of items it takes into one list (`inline`): 8 MiB.
pub(crate) const MAX_EXPANDED: usize = 1 << 23;

/// How many bytes the texts of one expansion may add up to, 256 MiB: each
/// list replaced in the text writes the whole text anew.
const MAX_WRITTEN: usize = 1 << 28;

/// What is said of a condition that its lists take past these limits.
pub(crate) const TOO_LONG: &str = "its lists make the condition longer than opentide expands";

/// Text after Falco's list expansion, with every byte's offset in the text
/// before it and the end of the source a byte stands for (`Offsets`).
pub(crate) struct Expanded {
    offsets: Offsets,
    /// The lists whose names the text held between delimiters, by their
    /// place in Falco's load order: those resolved.
    resolved: Vec<usize>,
    /// How many more bytes the expansion may write.
    budget: usize,
    /// Whether the expansion stopped short: the text is then no condition.
    pub(crate) too_long: bool,
}

impl Expanded {
    pub(crate) fn new(text: &str) -> Self {
        Expanded {
            offsets: Offsets::new(text),
            resolved: Vec::new(),
            budget: MAX_WRITTEN,
            too_long: false,
        }
    }

    /// The text after expansion.
    pub(crate) fn text(&self) -> &str {
        self.offsets.text()
    }

    /// The span of the original text a span of this one stands for.
    pub(crate) fn original(&self, span: expr::Span) -> (usize, usize) {
        self.offsets.original(span.start, span.end)
    }
}

/// Falco's `resolve_list` (`rule_loader_compiler.cpp`): every occurrence of
/// the list's name between delimiters becomes its items, quoted, comma-joined.
// unproved(no-decision): `resolve` does it; this keeps that it stopped
pub(crate) fn resolve_list(t: &mut Expanded, name: &str, items: &[String]) {
    if !t.offsets.resolve(name, items, MAX_EXPANDED, &mut t.budget) {
        t.too_long = true;
    }
}

/// A list as Falco's collector holds it once every definition is read
/// (`define_info` and `append_info` in `rule_loader_collector.cpp`): `index`
/// is where its name was first defined, `visibility` where it was last
/// defined or appended to.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
struct Held {
    name: String,
    items: Vec<String>,
    index: usize,
    visibility: usize,
}

/// Where the list of a name is.
#[verus_spec(r =>
    ensures
        match r {
            Some(k) => k < held@.len() && position(held@, name@) == Some(k as int),
            None => position(held@, name@) is None,
        },
)]
fn held_at(held: &[Held], name: &str) -> Option<usize> {
    let mut i = 0;
    proof! { assert(held@.take(0) =~= Seq::<Held>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= held@.len(),
            position(held@.take(i as int), name@) is None,
        decreases held@.len() - i,
    ))]
    while i < held.len() {
        proof! { assert(held@.take(i + 1).drop_last() =~= held@.take(i as int)); }
        if held[i].name.as_str() == name {
            proof! { lemma_position_prefix(held@, name@, i + 1); }
            return Some(i);
        }
        i += 1;
    }
    proof! { assert(held@.take(held@.len() as int) =~= held@); }
    None
}

/// Reads the definition at `at`: one of a name that is defined replaces its
/// items and keeps its index. An append is read as a definition with all the
/// items, which moves the visibility as Falco's does.
#[verus_spec(
    ensures
        match position(old(held)@, name@) {
            Some(k) => {
                &&& final(held)@ == old(held)@.update(k, final(held)@[k])
                &&& final(held)@[k].name == old(held)@[k].name
                &&& final(held)@[k].items == items
                &&& final(held)@[k].index == old(held)@[k].index
                &&& final(held)@[k].visibility == at
            },
            None => {
                &&& final(held)@ == old(held)@.push(final(held)@.last())
                &&& final(held)@.last().name@ == name@
                &&& final(held)@.last().items == items
                &&& final(held)@.last().index == at
                &&& final(held)@.last().visibility == at
            },
        },
)]
fn define(held: &mut Vec<Held>, at: usize, name: &str, items: Vec<String>) {
    match held_at(held.as_slice(), name) {
        Some(k) => {
            let index = held[k].index;
            let name = held.remove(k).name;
            held.insert(
                k,
                Held {
                    name,
                    items,
                    index,
                    visibility: at,
                },
            );
            proof! { assert(final(held)@ =~= old(held)@.update(k as int, final(held)@[k as int])); }
        }
        None => {
            held.push(Held {
                name: name.to_owned(),
                items,
                index: at,
                visibility: at,
            });
        }
    }
}

/// Adds an item to some, unless that takes more than `left` bytes.
#[verus_spec(r =>
    ensures
        r ==> texts(final(out)@) == texts(old(out)@).push(item@),
)]
fn add_within(out: &mut Vec<String>, item: &str, left: &mut usize) -> bool {
    let Some(less) = left.checked_sub(byte_len(item).saturating_add(2)) else {
        return false;
    };
    *left = less;
    out.push(item.to_owned());
    proof! { assert(texts(final(out)@) =~= texts(old(out)@).push(item@)); }
    true
}

/// The items Falco compiles for a list of this visibility
/// (`compile_list_infos`): an item that names a list whose index is below it
/// becomes that list's items as they are written, and only that once. `None`
/// where they take more than `limit` bytes.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> texts(of@) == inlined(held@, visibility, items@),
)]
fn inline(held: &[Held], visibility: usize, items: &[String], limit: usize) -> Option<Vec<String>> {
    let mut out: Vec<String> = Vec::new();
    let mut left = limit;
    let mut i = 0;
    proof! {
        assert(items@.take(0) =~= Seq::<String>::empty());
        assert(texts(out@) =~= Seq::<Seq<char>>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            texts(out@) == inlined(held@, visibility, items@.take(i as int)),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof_decl! { let ghost before = texts(out@); }
        proof! {
            assert(items@.take(i + 1).drop_last() =~= items@.take(i as int));
            assert(items@.take(i + 1).last() == items@[i as int]);
        }
        match held_at(held, items[i].as_str()) {
            Some(k) if held[k].index < visibility => {
                let of = held[k].items.as_slice();
                let mut j = 0;
                proof! { assert(before + texts(of@.take(0)) =~= before); }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        j <= of@.len(),
                        texts(out@) == before + texts(of@.take(j as int)),
                    decreases of@.len() - j,
                ))]
                while j < of.len() {
                    if !add_within(&mut out, of[j].as_str(), &mut left) {
                        return None;
                    }
                    proof! {
                        assert(before + texts(of@.take(j + 1)) =~= (before + texts(of@.take(j as int))).push(of@[j as int]@));
                    }
                    j += 1;
                }
                proof! { assert(of@.take(of@.len() as int) =~= of@); }
            }
            _ => {
                if !add_within(&mut out, items[i].as_str(), &mut left) {
                    return None;
                }
                proof! { assert(before.push(items@[i as int]@) =~= before + seq![items@[i as int]@]); }
            }
        }
        i += 1;
    }
    proof! { assert(items@.take(items@.len() as int) =~= items@); }
    Some(out)
}

/// The lists of a rule in the order Falco loads them, each with the items
/// Falco compiles for it. Made once for a rule; a copy shares it.
#[derive(Clone)]
pub struct Lists {
    loaded: std::sync::Arc<Loaded>,
}

struct Loaded {
    held: Vec<Held>,
    /// The compiled items of each list, worked out when its name is first
    /// resolved; `None` for one too long to be in a condition.
    items: Vec<std::sync::OnceLock<Option<Vec<String>>>>,
    /// The values libsinsp reads each list's items as, where they stand in
    /// for its name among a list's items ([`Lists::read`]).
    read: Vec<std::sync::OnceLock<Option<Vec<String>>>>,
}

impl Lists {
    /// The lists of a rule: those of Falco's default rules first, unless
    /// `default_rules` is false, then the rule's `own` in the order they are
    /// defined. A name that comes again replaces the list's items in its
    /// place; give an appended list once more with all its items.
    #[must_use]
    // unproved(library): it reads the catalog and keeps the default rules'
    // lists for the process; `define` reads each definition
    pub fn new(default_rules: bool, own: &[(String, Vec<String>)]) -> Self {
        static DEFAULTS: std::sync::OnceLock<Lists> = std::sync::OnceLock::new();
        let own = own.iter().map(|(n, i)| (n.as_str(), i.as_slice()));
        if !default_rules {
            return Self::load(Vec::new(), 0, own);
        }
        let defaults = DEFAULTS.get_or_init(|| {
            let catalog = Catalog::cached();
            let defaults = catalog.list_order.iter().filter_map(|name| {
                let list = catalog.lists.get(name)?;
                Some((name.as_str(), list.items.as_slice()))
            });
            Self::load(Vec::new(), 0, defaults)
        });
        if own.len() == 0 {
            return defaults.clone();
        }
        let held = defaults.loaded.held.clone();
        let at = held.len();
        Self::load(held, at, own)
    }

    /// Reads definitions after those already held, the first at `from`.
    // unproved(no-decision): each definition goes to `define`, in order
    fn load<'a>(
        mut held: Vec<Held>,
        from: usize,
        definitions: impl Iterator<Item = (&'a str, &'a [String])>,
    ) -> Self {
        for (at, (name, items)) in (from..).zip(definitions) {
            define(&mut held, at, name, items.to_vec());
        }
        let items = held.iter().map(|_| std::sync::OnceLock::new()).collect();
        let read = held.iter().map(|_| std::sync::OnceLock::new()).collect();
        Lists {
            loaded: std::sync::Arc::new(Loaded { held, items, read }),
        }
    }

    fn len(&self) -> usize {
        self.loaded.held.len()
    }

    // unproved(no-decision): the name of the list at a place
    fn name(&self, i: usize) -> Option<&str> {
        self.loaded.held.get(i).map(|h| h.name.as_str())
    }

    fn place(&self, name: &str) -> Option<usize> {
        held_at(&self.loaded.held, name)
    }

    /// The items Falco compiles for list `i` ([`inline`]).
    // unproved(library): it keeps what `inline` gives behind a lock
    fn items(&self, i: usize) -> Option<&[String]> {
        let held = self.loaded.held.get(i)?;
        self.loaded
            .items
            .get(i)?
            .get_or_init(|| {
                inline(
                    &self.loaded.held,
                    held.visibility,
                    &held.items,
                    MAX_EXPANDED,
                )
            })
            .as_deref()
    }

    /// The names of the lists whose items are read where `i`'s name is
    /// resolved: its own, and those it names.
    // unproved(no-promise): which names a module says it read; no alert
    // depends on it
    fn names_read(&self, i: usize) -> impl Iterator<Item = &str> {
        let held = self.loaded.held.get(i);
        let visibility = held.map_or(0, |h| h.visibility);
        let inside = held
            .into_iter()
            .flat_map(|h| h.items.iter())
            .filter(move |item| {
                self.place(item)
                    .and_then(|k| self.loaded.held.get(k))
                    .is_some_and(|r| r.index < visibility)
            })
            .map(String::as_str);
        self.name(i).into_iter().chain(inside)
    }

    /// The values libsinsp reads list `i`'s items as, where they stand in
    /// for its name among a list's items; `None` where one reads otherwise
    /// or names a list expanded after it.
    // unproved(library): it keeps what `read_back` gives behind a `OnceLock`,
    // which vstd says nothing of
    fn read(&self, i: usize) -> Option<&[String]> {
        let later = self.loaded.held.get(i + 1..)?;
        let items = self.items(i)?;
        self.loaded
            .read
            .get(i)?
            .get_or_init(|| {
                items
                    .iter()
                    .map(|item| {
                        let (value, bare) = read_back(item)?;
                        let named_later = if bare {
                            // A bare item holds no delimiter: it names a
                            // list when it is the name.
                            later.iter().any(|h| h.name == *item)
                        } else {
                            later.iter().any(|h| mentions(item, &h.name))
                        };
                        (!named_later).then_some(value)
                    })
                    .collect()
            })
            .as_deref()
    }
}

/// The lists Falco would expand: the block's after the default rules' (a
/// later definition replaces), or with a snapshot after the tenants'
/// ([`definitions_in_order`]). Without lists of the block's own nor a
/// snapshot they are the default rules' alone, loaded once per process;
/// otherwise, the last block's are kept per thread. Loading every default list
/// for each condition was most of its analysis.
// unproved(library): the last lists are kept in a `thread_local` `RefCell`, and
// found by the equality of `BTreeMap`s, which Verus does not read
fn lists_in_order(ctx: &Context) -> Lists {
    type Tenants = Vec<(String, std::sync::Arc<opentide_core::sysdig::TenantNames>)>;
    type Last = Option<(
        BTreeMap<String, Vec<String>>,
        Vec<String>,
        Tenants,
        Option<std::sync::Arc<[opentide_core::sysdig::Definition]>>,
        Vec<String>,
        Lists,
    )>;
    thread_local! {
        /// The last block's lists, their order and its snapshotted tenants,
        /// and what they load to: a block's conditions, exceptions and
        /// tunings expand them in turn.
        static LAST: std::cell::RefCell<Last> = const { std::cell::RefCell::new(None) };
    }
    if ctx.lists.is_empty() && !ctx.snapshotted() && workspace_lists(ctx).is_empty() {
        return Lists::new(true, &[]);
    }
    // The expansion reads the tenants' lists, not their names.
    let same_tenants = |tenants: &Tenants| {
        tenants.len() == ctx.tenants.len()
            && tenants
                .iter()
                .zip(&ctx.tenants)
                .all(|((_, x), (_, y))| std::sync::Arc::ptr_eq(x, y))
    };
    if let Some(hit) = LAST.with(|last| {
        last.borrow()
            .as_ref()
            .filter(|(lists, order, tenants, definitions, reached, _)| {
                *lists == ctx.lists
                    && *order == ctx.list_order
                    && same_tenants(tenants)
                    && same_definitions(definitions.as_ref(), ctx.definitions.as_ref())
                    && *reached == reached_tenants(ctx)
            })
            .map(|(_, _, _, _, _, loaded)| loaded.clone())
    }) {
        return hit;
    }
    let definitions = definitions_in_order(ctx);
    let definitions = definitions.iter().map(|(n, i)| (n.as_str(), i.as_slice()));
    let loaded = Lists::load(Vec::new(), 0, definitions);
    LAST.with(|last| {
        *last.borrow_mut() = Some((
            ctx.lists.clone(),
            ctx.list_order.clone(),
            ctx.tenants.clone(),
            ctx.definitions.clone(),
            reached_tenants(ctx),
            loaded.clone(),
        ));
    });
    loaded
}

/// Both hold no definitions, or the same ones.
fn same_definitions(
    a: Option<&std::sync::Arc<[opentide_core::sysdig::Definition]>>,
    b: Option<&std::sync::Arc<[opentide_core::sysdig::Definition]>>,
) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => std::sync::Arc::ptr_eq(a, b),
        _ => false,
    }
}

/// The tenants the rule reaches, as the cache of the expansion keys on them.
fn reached_tenants(ctx: &Context) -> Vec<String> {
    if ctx.definitions.is_none() {
        return Vec::new();
    }
    ctx.reached()
        .map(|r| r.into_iter().map(str::to_owned).collect())
        .unwrap_or_default()
}

/// The workspace's lists that every tenant the rule reaches has, by name, in
/// file order, each with its base's items followed by its appends' in file
/// order (the order deploy follows too). A list the tenants have with other
/// items stays a name, as with snapshots; one only appended to has no base
/// and is not one.
fn workspace_lists(ctx: &Context) -> Vec<(String, Vec<String>)> {
    use opentide_core::sysdig::DefinitionKind::List;
    if ctx.definitions.is_none() {
        return Vec::new();
    }
    let mut names: Vec<&str> = Vec::new();
    for d in ctx.definitions().iter().filter(|d| d.kind == List) {
        if !names.contains(&d.name.as_str()) {
            names.push(&d.name);
        }
    }
    let reached = ctx.reached();
    names
        .into_iter()
        .filter(|name| {
            !matches!(
                ctx.workspace_list(name),
                crate::WorkspaceName::NotDeployed(_)
            )
        })
        .filter_map(|name| {
            let variants: Vec<Option<Vec<String>>> = match &reached {
                None => vec![ctx.workspace_pieces(List, name, None)],
                Some(reached) => reached
                    .iter()
                    .map(|t| ctx.workspace_pieces(List, name, Some(t)))
                    .collect(),
            };
            let mut distinct: Vec<Vec<String>> = Vec::new();
            for items in variants.into_iter().flatten() {
                if !distinct.contains(&items) {
                    distinct.push(items);
                }
            }
            match distinct.as_slice() {
                [items] => Some((name.to_owned(), items.clone())),
                _ => None,
            }
        })
        .collect()
}

/// The definitions of lists as Falco would read them for the rule, a name as
/// often as it is defined or appended to.
// unproved(vendor): which definitions a rule reaches, and in what order, is
// Falco's loading order and Sysdig's resolution
fn definitions_in_order(ctx: &Context) -> Vec<(String, Vec<String>)> {
    // The default lists in their load order, then the block's in block order
    // (a block list of a default's name replaces it in place).
    //
    // With a snapshot the bundled defaults are not consulted (sysdig-1.1
    // 1.7): the tenants' lists stand in their place, a tenant list of a
    // default's name with the tenant's items. Only a list every tenant
    // defines with the same items expands; one they define otherwise keeps
    // its name, and one some tenant lacks is `falco_unknown_list`.
    let catalog = Catalog::cached();
    let mut out: Vec<(String, Vec<String>)> = match tenant_lists(ctx) {
        None => catalog
            .list_order
            .iter()
            .filter_map(|name| Some((name.clone(), catalog.lists.get(name)?.items.clone())))
            .collect(),
        // The tenants' lists of a default's name in the defaults' load
        // order, then the others in name order.
        Some(lists) => catalog
            .list_order
            .iter()
            .map(String::as_str)
            .filter(|n| lists.contains_key(n))
            .chain(
                lists
                    .keys()
                    .copied()
                    .filter(|n| !catalog.lists.contains_key(*n)),
            )
            .filter_map(|name| Some((name.to_owned(), lists.get(name)?.to_vec())))
            .collect(),
    };
    // The workspace's definitions come between the two (sysdig-1.1 1.13,
    // Resolution): after the defaults and the tenants', before the block. An
    // entry that appends to a list moves its visibility.
    let workspace = workspace_lists(ctx);
    if !workspace.is_empty() {
        for d in ctx.definitions() {
            if d.kind == opentide_core::sysdig::DefinitionKind::List
                && let Some(list) = workspace.iter().find(|(name, _)| *name == d.name)
            {
                out.push(list.clone());
            }
        }
    }
    let block_order: Vec<&String> = if ctx.list_order.is_empty() {
        ctx.lists.keys().collect()
    } else {
        ctx.list_order.iter().collect()
    };
    for name in block_order {
        if let Some(items) = ctx.lists.get(name) {
            out.push((name.clone(), items.clone()));
        }
    }
    out
}

/// With a snapshot, the lists every snapshotted tenant defines with the
/// same items, by name; `None` without one.
fn tenant_lists(ctx: &Context) -> Option<BTreeMap<&str, &[String]>> {
    let ((_, first), rest) = ctx.tenants.split_first()?;
    Some(
        first
            .lists
            .iter()
            .filter(|(name, items)| {
                rest.iter()
                    .all(|(_, names)| names.lists.get(*name) == Some(*items))
            })
            .map(|(name, items)| (name.as_str(), items.as_slice()))
            .collect(),
    )
}

pub(crate) fn expand_lists(text: &str, ctx: &Context) -> Expanded {
    expand_with(text, &lists_in_order(ctx))
}

/// Falco's `parse_condition` as far as the lists go: each list's name is
/// replaced once, in load order, in quoted text too. It stops, `too_long`,
/// where a list takes it past [`MAX_EXPANDED`] or [`MAX_WRITTEN`].
// unproved(library): the lists are kept behind `OnceLock`; each name is
// replaced by `resolve`, which is proved
fn expand_with(text: &str, lists: &Lists) -> Expanded {
    let mut t = Expanded::new(text);
    for i in 0..lists.len() {
        let Some(name) = lists.name(i) else { break };
        if !occurs_delimited(t.text(), name) {
            continue;
        }
        t.resolved.push(i);
        match lists.items(i) {
            Some(items) => resolve_list(&mut t, name, items),
            None => t.too_long = true,
        }
        if t.too_long {
            break;
        }
    }
    t
}

/// Where a span of the tree of an expanded text stands in the text as written,
/// where the first `shift` bytes of the tree's places are before the text (a
/// tuning's fragment, see [`crate::condition`]).
#[verus_spec(r =>
    requires
        at.start <= at.end,
    ensures
        r.start <= r.end,
        at.end <= shift ==> r == at,
        at.start < shift ==> r.start == at.start,
)]
fn placed(offsets: &Offsets, at: expr::Span, shift: usize) -> expr::Span {
    if at.end <= shift {
        return at;
    }
    let (first, last) = offsets.original(at.start.saturating_sub(shift), at.end - shift);
    let start = if at.start < shift {
        at.start
    } else {
        first.saturating_add(shift)
    };
    expr::Span {
        start,
        end: last.saturating_add(shift),
    }
}

/// [`crate::condition_with`], with the names of the lists that were read.
// unproved(library): the parse is `crate::condition`'s; `placed` puts each of
// its places in the text as written
pub(crate) fn condition_reading(
    source: &str,
    lists: &Lists,
) -> Result<(expr::Expr, usize, Vec<String>), expr::ParseError> {
    let expanded = expand_with(source, lists);
    if expanded.too_long {
        return Err(expr::ParseError {
            message: TOO_LONG.to_owned(),
            offset: 0,
        });
    }
    let mut read: Vec<String> = Vec::new();
    for &i in &expanded.resolved {
        for name in lists.names_read(i) {
            if !read.iter().any(|n| n == name) {
                read.push(name.to_owned());
            }
        }
    }
    match crate::condition(expanded.text()) {
        Ok((ast, shift)) => {
            let ast = if expanded.text() == source {
                ast
            } else {
                ast.map_spans(&|at| placed(&expanded.offsets, at, shift))
            };
            Ok((ast, shift, read))
        }
        Err(e) => {
            let (offset, _) = expanded.offsets.original(e.offset, e.offset);
            Err(expr::ParseError {
                message: e.message,
                offset,
            })
        }
    }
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
// unproved(vendor): the tree libsinsp builds of the expanded text is its
// parser's, of which `grammar` states only what it accepts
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
        let name = lists.name(i)?;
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
        // past the opening one, closes the string; it must end the item. The
        // lexer's own scan (`opentide_parse::quoted_body` under libsinsp's rule).
        let rule = if q == b'"' {
            crate::lexer::DOUBLE
        } else {
            crate::lexer::SINGLE
        };
        let close = opentide_parse::quoted_body(b, 1, rule).ok()? - 1;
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
    // A backspace is a blank to libsinsp (`lex_blank`).
    let rest = text.trim_start_matches(|c: char| c.is_whitespace() || c == '\u{8}');
    let start = text.len() - rest.len();
    for kw in ["and", "or"] {
        if let Some(after) = rest.strip_prefix(kw)
            && after.starts_with([' ', '\t', '\u{8}', '\n', '\r', '('])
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

/// How many items the list `name` expands to: the block's or the default
/// one's, else the workspace's (sysdig-1.1 1.13, through `lists_in_order`), else a tenant's
/// (#3493), the first snapshot that has it.
// unproved(vendor): which list a name means, of the rule's, the workspace's and
// a tenant's, is Sysdig's resolution
fn list_len(ctx: &Context, name: &str) -> usize {
    let lists = lists_in_order(ctx);
    lists
        .place(name)
        .and_then(|i| lists.items(i))
        .map(<[String]>::len)
        .or_else(|| {
            ctx.tenants
                .iter()
                .find_map(|(_, names)| names.lists.get(name).map(Vec::len))
        })
        .unwrap_or(0)
}

/// The bare names in check positions of *text* (the macros it uses), after the
/// context's lists are expanded as Falco does. `None` when it does not parse.
// unproved(library): the names are read off a `rowan` tree, which Verus does not
// read
pub fn check_position_names(text: &str, ctx: &Context) -> Option<Vec<String>> {
    let expanded = expand_lists(text, ctx);
    if expanded.too_long {
        return None;
    }
    let ast = crate::lower::parse_plain(expanded.text()).ok()?;
    let mut out = Vec::new();
    collect_identifiers(&ast, &mut out);
    Some(out.into_iter().map(|(name, _)| name).collect())
}

/// Whether *name* occurs in *text* with a `resolve_list` delimiter (the text's
/// start or end, a blank, `(`, `)`, `,`, or `=`) on each side.
pub fn occurs_delimited(text: &str, name: &str) -> bool {
    // Every list's name is looked for in every condition, and most are not in
    // it: `contains` says so with far less work than `find` prepares.
    if name.is_empty() || !text.contains(name) {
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

/// The names among a list operator's values in parentheses
/// (`proc.name in (shell_binaries)`), each with its span, written bare in
/// `text` (a quoted item is a literal: Falco expands no list there).
pub(crate) fn collect_listed_names(
    e: &expr::Expr,
    text: &str,
    out: &mut Vec<(String, expr::Span)>,
) {
    use expr::Expr;
    match e {
        Expr::And(c, _) | Expr::Or(c, _) => {
            for x in c {
                collect_listed_names(x, text, out);
            }
        }
        Expr::Not(c, _) => collect_listed_names(c, text, out),
        Expr::Binary { op, right, .. } => {
            let list_op = expr::LIST_OPERATORS.contains(&op.as_str()) || op.contains(' ');
            if list_op && let Expr::List(items, _) = &**right {
                for (item, span) in items {
                    if text.get(span.start..span.end) == Some(item.as_str()) {
                        out.push((item.clone(), *span));
                    }
                }
            }
        }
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

/// The source whose Sysdig validator refuses a list operator with a bare
/// right side (#3494).
pub(crate) const BARE_OPERAND_REFUSED_SOURCE: &str = "k8s_audit";

/// A list operator (`in`, `intersects`, `pmatch`) whose right side is a
/// bare word or name, not a list in parentheses: the operator and the word. Read off the text
/// before list expansion, so a block list's name counts too: Sysdig's
/// `k8s_audit` validator refuses `ka.verb in create` and
/// `ka.verb in my_list` alike, where libsinsp reads a value or a list
/// reference (#3494).
pub(crate) fn collect_bare_list_operands(
    e: &expr::Expr,
    out: &mut Vec<(String, String, expr::Span)>,
) {
    use expr::Expr;
    match e {
        Expr::And(c, _) | Expr::Or(c, _) => {
            for x in c {
                collect_bare_list_operands(x, out);
            }
        }
        Expr::Not(c, _) => collect_bare_list_operands(c, out),
        Expr::Binary { op, right, .. } => {
            if expr::LIST_OPERATORS.contains(&op.as_str())
                && let Expr::Value(v, span) = &**right
            {
                out.push((op.clone(), v.clone(), *span));
            }
        }
        _ => {}
    }
}

// List expansion, proved with Verus (#2644): `Offsets::resolve` writes, in one
// pass, the text core's `falco::resolve` gives (the spec `resolve_list` there
// is proved against too), with the items written as Falco does
// (`substitute_spec`), and `map` and `map_end` stay as long as the text,
// non-decreasing and inside the text before expansion (`Offsets::wf`);
// `original` returns a span inside it. Searching for a name is `str::find`
// (`find_from`, trusted). A normal build erases the specs and proofs.

/* The expansion. */

/// The first occurrence of `name` in `text` at or after the boundary
/// `from`: `str::find`, which has no Verus specification.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        is_char_boundary(encode_utf8(text@), from as int),
    ensures
        match r {
            Some(i) => from <= i && bytes_at(encode_utf8(text@), encode_utf8(name@), i as int)
                && forall|p: int|
                from <= p < i ==> !#[trigger] bytes_at(encode_utf8(text@), encode_utf8(name@), p),
            None => forall|p: int|
                from <= p ==> !#[trigger] bytes_at(encode_utf8(text@), encode_utf8(name@), p),
        },
)]
fn find_from(text: &str, from: usize, name: &str) -> Option<usize> {
    // The last search of a text finds nothing: `contains` says so with far
    // less work than `find` prepares.
    text.get(from..)
        .filter(|rest| rest.contains(name))
        .and_then(|rest| rest.find(name))
        .map(|i| i + from)
}

/// The bytes of `s`.
#[verus_spec(r => ensures r@ == encode_utf8(s@))]
fn bytes(s: &str) -> &[u8] {
    s.as_bytes()
}

/// The length of `s` in bytes (`str::len`, which Verus does not bound).
#[verus_spec(r => ensures r == encode_utf8(s@).len())]
fn byte_len(s: &str) -> usize {
    let b = s.as_bytes();
    b.len()
}

/// `str::ceil_char_boundary`: the first boundary at or after `raw`, the
/// end past it.
#[verus_spec(q => ensures ceiled(encode_utf8(text@), raw as int, q as int))]
fn ceil_boundary(text: &str, raw: usize) -> usize {
    let len = byte_len(text);
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(encode_utf8(text@));
    }
    if raw >= len {
        return len;
    }
    let mut q = raw;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            raw <= q <= len,
            len == encode_utf8(text@).len(),
            is_char_boundary(encode_utf8(text@), len as int),
            forall|p: int| raw <= p < q ==> !#[trigger] is_char_boundary(encode_utf8(text@), p),
        decreases len - q,
    ))]
    while !text.is_char_boundary(q) {
        q += 1;
    }
    q
}

/// A blank byte.
#[verus_spec(r => ensures r == blank_code(b))]
fn blank_byte(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

/// A delimiter byte.
#[verus_spec(r =>
    ensures
        r == (b == 32 || b == 9 || b == 10 || b == 13 || b == 40 || b == 41 || b == 44 || b == 61),
)]
fn delimiter_byte(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')' | b',' | b'=')
}

#[verus_verify]
impl Offsets {
    /// The text.
    #[verus_spec(r => ensures r@ == self.view())]
    fn text(&self) -> &str {
        self.text.as_str()
    }

    /// The span of the original text a span of this one stands for.
    #[verus_spec(r =>
        ensures
            r.0 <= r.1 <= self.source(),
            r.0 == self.first(start as int),
            r.1 == self.last(start as int, end as int),
    )]
    fn original(&self, start: usize, end: usize) -> (usize, usize) {
        proof! {
            use_type_invariant(self);
        }
        let len = self.map.len();
        let first = if start < len {
            self.map[start]
        } else if len > 0 {
            self.map[len - 1] + 1
        } else {
            0
        };
        let last = if end > start && end <= len {
            self.map_end[end - 1]
        } else {
            first
        };
        (first, if last > first { last } else { first })
    }
}

/// Text after Falco's list expansion, with every byte's offset in the text
/// before it (`map`) and the end of the source a byte stands for (`map_end`).
#[verus_verify]
struct Offsets {
    text: String,
    map: Vec<usize>,
    map_end: Vec<usize>,
    /// The length of the text before expansion.
    #[cfg(verus_keep_ghost_body)]
    source: Ghost<nat>,
}

#[verus_verify]
impl Offsets {
    /// `text` before any expansion: every byte its own.
    #[verus_spec(r => ensures r.view() == text@, r.source() == encode_utf8(text@).len())]
    fn new(text: &str) -> Self {
        let len = byte_len(text);
        let mut map = Vec::with_capacity(len);
        let mut map_end = Vec::with_capacity(len);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= len,
                map@ == Seq::new(i as nat, |j: int| j as usize),
                map_end@ == Seq::new(i as nat, |j: int| (j + 1) as usize),
            decreases len - i,
        ))]
        while i < len {
            map.push(i);
            map_end.push(i + 1);
            proof! {
                assert(map@ =~= Seq::new((i + 1) as nat, |j: int| j as usize));
                assert(map_end@ =~= Seq::new((i + 1) as nat, |j: int| (j + 1) as usize));
            }
            i += 1;
        }
        proof_with! { source: Ghost(len as nat) }
        Offsets {
            text: text.to_owned(),
            map,
            map_end,
        }
    }

    /// The first occurrence of `name` at or after `next`, the `from`th
    /// character, and its character index.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::manual_map,
            reason = "the arms hold proofs, which a build erases"
        )
    )]
    #[verus_spec(r =>
        with
            Ghost(from): Ghost<int>,
            -> r_ghost: Ghost<int>
        requires
            name@.len() > 0,
            next <= encode_utf8(self.view()).len(),
            (0 <= from <= self.view().len() && next == off(self.view(), from)) || (from
                > self.view().len() && next == encode_utf8(self.view()).len()),
        ensures
            r is None ==> find_spec(self.view(), name@, from) is None,
            r matches Some(found) ==> {
                &&& find_spec(self.view(), name@, from) == Some(r_ghost@)
                &&& 0 <= r_ghost@
                &&& r_ghost@ + name@.len() <= self.view().len()
                &&& found == off(self.view(), r_ghost@)
                &&& found + encode_utf8(name@).len() == off(self.view(), r_ghost@ + name@.len())
                &&& next <= found
            },
    )]
    fn occurrence(&self, next: usize, name: &str) -> Option<usize> {
        proof_decl! { let ghost t = self.text@; }
        proof_decl! { let ghost n = name@; }
        proof! {
            if from <= t.len() {
                lemma_offset_boundary(t, from);
            } else {
                encode_utf8_valid_utf8(t);
                is_char_boundary_start_end_of_seq(encode_utf8(t));
            }
        }
        match find_from(self.text.as_str(), next, name) {
            None => {
                proof! {
                    if from <= t.len() {
                        lemma_find_none(t, n, from);
                    }
                }
                proof_with! { |= Ghost(0) }
                None
            }
            Some(found) => {
                proof! {
                    lemma_match_boundary(t, n, found as int);
                }
                proof_decl! { let ghost k = lemma_boundary_offset(t, found as int); }
                proof! {
                    if from > t.len() {
                        assert(false);
                    }
                    if k < from {
                        lemma_off_mono(t, k, from);
                    }
                    lemma_find_some(t, n, from, k);
                    lemma_find(t, n, from);
                    lemma_off_mono(t, from, k);
                    lemma_match(t, n, k);
                    assert(t.take(k + n.len()) =~= t.take(k) + n);
                    encode_utf8_concat(t.take(k), n);
                }
                proof_with! { |= Ghost(k) }
                Some(found)
            }
        }
    }

    /// Falco's `resolve_list` (`rule_loader_compiler.cpp`): every occurrence
    /// of `name` between delimiters becomes `items`, quoted, comma-joined, in
    /// one pass. `false`, the text as it was, where the text written grows
    /// past `limit` bytes or past what `budget` leaves; `budget` is charged
    /// with the bytes of the new text.
    #[expect(clippy::too_many_lines, reason = "most of it is its proof")]
    #[verus_spec(r =>
        ensures
            final(self).source() == old(self).source(),
            r ==> final(self).view() == resolve(old(self).view(), name@, substitute_spec(texts(items@))),
            r && name@.len() > 0 ==> encode_utf8(final(self).view()).len() <= limit
                && *final(budget) == *old(budget) - encode_utf8(final(self).view()).len(),
            !r ==> final(self).view() == old(self).view() && *final(budget) == *old(budget)
                && grew_past(
                old(self).view(),
                name@,
                substitute_spec(texts(items@)),
                0,
                if limit <= *old(budget) { limit as int } else { *old(budget) as int },
            ),
    )]
    fn resolve(&mut self, name: &str, items: &[String], limit: usize, budget: &mut usize) -> bool {
        proof_decl! { let ghost t = self.text@; }
        proof_decl! { let ghost n = name@; }
        proof_decl! { let ghost s = substitute_spec(texts(items@)); }
        let name_len = byte_len(name);
        if name_len == 0 {
            proof! {
                if n.len() > 0 {
                    lemma_first(n);
                }
                assert(resolve_from(t, n, s, 0) == t);
            }
            return true;
        }
        proof! {
            if n.len() == 0 {
                assert(encode_utf8(n).len() == 0);
            }
            use_type_invariant(&*self);
        }
        let sub = substitute(items);
        let room = if limit <= *budget { limit } else { *budget };
        let len = byte_len(self.text.as_str());
        let mut out = Written {
            text: String::new(),
            map: Vec::new(),
            map_end: Vec::new(),
        };
        // The bytes of the text before `copied` are in `out`, and the search
        // goes on at `next`.
        let mut copied: usize = 0;
        let mut next: usize = 0;
        proof_decl! { let ghost mut c: int = 0; }
        proof_decl! { let ghost mut from: int = 0; }
        proof! {
            assert(t.take(0) =~= Seq::<char>::empty());
            assert(out.text@ + t.skip(0) =~= t);
            assert(encode_utf8(out.text@).len() == 0);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.view() == t,
                self.source() == old(self).source(),
                t == old(self).view(),
                n == name@,
                n.len() > 0,
                name_len == encode_utf8(n).len(),
                len == encode_utf8(t).len(),
                sub@ == s,
                s == substitute_spec(texts(items@)),
                room == (if limit <= *old(budget) { limit } else { *old(budget) }),
                *budget == *old(budget),
                out.ok(self.source()),
            invariant_except_break
                out.below(self, copied as int),
                0 <= c <= from <= t.len(),
                copied == off(t, c),
                next == off(t, from),
                resolve_from(out.text@ + t.skip(c), n, s, out.text@.len() + from - c) == resolve(t, n, s),
                grew_past(out.text@ + t.skip(c), n, s, out.text@.len() + from - c, room as int)
                    ==> grew_past(t, n, s, 0, room as int),
            ensures
                out.below(self, copied as int),
                0 <= c <= t.len(),
                copied == off(t, c),
                out.text@ + t.skip(c) == resolve(t, n, s),
                encode_utf8(out.text@ + t.skip(c)).len() > room ==> grew_past(t, n, s, 0, room as int),
            decreases len - next,
        ))]
        loop {
            proof! {
                lemma_find_behind(out.text@, t, n, c, from);
                lemma_split(t, from);
            }
            proof_with! { Ghost(from) => Ghost(k) }
            let occurrence = self.occurrence(next, name);
            let Some(found) = occurrence else {
                proof! {
                    lemma_resolve_none(out.text@ + t.skip(c), n, s, out.text@.len() + from - c);
                }
                break;
            };
            proof_decl! { let ghost at = out.text@.len() + from - c; }
            proof! {
                lemma_find(t, n, from);
                lemma_copied(out.text@, t, c, k);
                lemma_off_mono(t, from, k);
                lemma_off_mono(t, c, from);
                lemma_split(t, k + n.len());
                lemma_off_mono(t, k, k + n.len());
            }
            proof_with! { Ghost(c), Ghost(k) }
            out.copy(self, copied, found);
            copied = found;
            proof! {
                c = k;
                lemma_step(out.text@, t, k, n, s, at);
            }
            let e = found + name_len;
            proof_with! { Ghost(t), Ghost(k + n.len()) }
            let alone = stands(out.text.as_str(), bytes(self.text.as_str()), e);
            if alone {
                proof_decl! { let ghost d = behind(out.text@, t, k + n.len(), s.len() == 0); }
                proof_with! { Ghost(k), Ghost(k + n.len()) }
                let (stop, lead) = out.substitute_name(self, found, e, sub.as_str());
                if byte_len(out.text.as_str()) > room {
                    return false;
                }
                copied = stop;
                proof! {
                    c = d;
                    lemma_split(t, c);
                    lemma_off_mono(t, k, k + n.len());
                    lemma_off_mono(t, k + n.len(), c);
                    lemma_off_end(t);
                }
                // Falco's `find(name, start + 1)`: with no blank written before
                // the items, one byte of the rest is passed over.
                if lead || stop >= len {
                    next = stop;
                    proof! {
                        if !lead {
                            if c < t.len() {
                                lemma_off_mono(t, c, t.len() as int);
                            }
                            let u = out.text@ + t.skip(c);
                            assert(find_spec(u, n, out.text@.len() as int) is None);
                            assert(find_spec(u, n, out.text@.len() + 1int) is None);
                        }
                        from = c;
                    }
                } else {
                    next = ceil_boundary(self.text.as_str(), stop + 1);
                    proof! {
                        if c >= t.len() {
                            assert(off(t, c) == len);
                        }
                        lemma_ceil_next(t, c, next as int);
                        from = c + 1;
                    }
                }
            } else {
                next = ceil_boundary(self.text.as_str(), found + 1);
                proof! {
                    lemma_ceil_next(t, k, next as int);
                    from = k + 1;
                }
            }
        }
        proof! {
            lemma_split(t, c);
            lemma_off_end(t);
            assert(t.subrange(c, t.len() as int) =~= t.skip(c));
        }
        proof_with! { Ghost(c), Ghost(t.len() as int) }
        out.copy(self, copied, len);
        let written = byte_len(out.text.as_str());
        if written > room {
            return false;
        }
        *budget -= written;
        proof_decl! { let ghost source = self.source@; }
        proof_with! { source: Ghost(source) }
        let expanded = Offsets {
            text: out.text,
            map: out.map,
            map_end: out.map_end,
        };
        *self = expanded;
        true
    }
}

/// What one pass over a list's name has written, with every byte's places in
/// the text before expansion, as `Offsets` holds them.
#[verus_verify]
struct Written {
    text: String,
    map: Vec<usize>,
    map_end: Vec<usize>,
}

#[verus_verify]
impl Written {
    /// Adds the bytes `start..end` of `from`, characters `cs..ce`, with their
    /// places.
    #[verus_spec(
        with
            Ghost(cs): Ghost<int>,
            Ghost(ce): Ghost<int>
        requires
            from.wf(),
            old(self).ok(from.source()),
            old(self).below(from, start as int),
            0 <= cs <= ce <= from.view().len(),
            start == off(from.view(), cs),
            end == off(from.view(), ce),
        ensures
            final(self).ok(from.source()),
            final(self).below(from, end as int),
            final(self).text@ == old(self).text@ + from.view().subrange(cs, ce),
    )]
    fn copy(&mut self, from: &Offsets, start: usize, end: usize) {
        proof_decl! { let ghost t = from.text@; }
        proof! {
            use_type_invariant(from);
            lemma_offset_boundary(t, cs);
            lemma_offset_boundary(t, ce);
            lemma_split(t, ce);
            lemma_off_mono(t, cs, ce);
            encode_utf8_valid_utf8(t);
            lemma_split(t.take(ce), cs);
            assert(t.take(ce).take(cs) =~= t.take(cs));
            assert(t.take(ce).skip(cs) =~= t.subrange(cs, ce));
        }
        let (head, _) = from.text.as_str().split_at(end);
        proof! { encode_utf8_decode_utf8(head@); encode_utf8_decode_utf8(t.take(ce)); }
        proof! {
            assert(t.take(ce).take(cs) =~= t.take(cs));
            lemma_offset_boundary(t.take(ce), cs);
        }
        let (_, part) = head.split_at(start);
        proof! {
            encode_utf8_decode_utf8(part@);
            encode_utf8_decode_utf8(t.subrange(cs, ce));
            encode_utf8_concat(old(self).text@, t.subrange(cs, ce));
        }
        self.text.push_str(part);
        self.map.extend_from_slice(&from.map[start..end]);
        self.map_end.extend_from_slice(&from.map_end[start..end]);
        proof! {
            let a = start as int;
            let b = end as int;
            assert(self.map@ =~= old(self).map@ + from.map@.subrange(a, b));
            assert(self.map_end@ =~= old(self).map_end@ + from.map_end@.subrange(a, b));
            lemma_appended(
                old(self).map@,
                old(self).map_end@,
                from.map@,
                from.map_end@,
                a,
                b,
                encode_utf8(t).len() as int,
                from.source() as int,
            );
        }
    }

    /// Takes the last character off, which is one byte.
    #[verus_spec(
        with
            Ghost(source): Ghost<nat>
        requires
            old(self).ok(source),
            old(self).text@.len() > 0,
            (old(self).text@.last() as u32) < 0x80,
        ensures
            final(self).ok(source),
            final(self).text@ == old(self).text@.drop_last(),
            forall|from: &Offsets, at: int| old(self).below(from, at) ==> #[trigger] final(self).below(from, at),
    )]
    fn pop(&mut self) {
        proof! {
            let t = self.text@;
            lemma_off_end(t);
            lemma_byte_before(t, t.len() as int);
            lemma_scalar(t.last());
            assert(t.take(t.len() - 1) =~= t.drop_last());
            assert(t =~= t.drop_last().push(t.last()));
            encode_utf8_push(t.drop_last(), t.last());
        }
        self.text.pop();
        self.map.pop();
        self.map_end.pop();
    }

    /// Takes the blanks at the end off.
    #[verus_spec(
        with
            Ghost(source): Ghost<nat>
        requires
            old(self).ok(source),
        ensures
            final(self).ok(source),
            final(self).text@ == trimmed(old(self).text@),
            forall|from: &Offsets, at: int| old(self).below(from, at) ==> #[trigger] final(self).below(from, at),
    )]
    fn trim(&mut self) {
        proof! { assert(old(self).text@.take(old(self).text@.len() as int) =~= old(self).text@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ok(source),
                self.text@.len() <= old(self).text@.len(),
                self.text@ == old(self).text@.take(self.text@.len() as int),
                skip_left(old(self).text@, self.text@.len() as int) == skip_left(
                    old(self).text@,
                    old(self).text@.len() as int,
                ),
                forall|from: &Offsets, at: int| old(self).below(from, at) ==> #[trigger] self.below(from, at),
            decreases self.text@.len(),
        ))]
        while ends_blank(self.text.as_str()) {
            proof_decl! { let ghost before = self.text@; }
            proof! { lemma_scalar(before.last()); }
            proof_with! { Ghost(source) }
            self.pop();
            proof! {
                assert(self.text@ =~= old(self).text@.take(self.text@.len() as int));
            }
        }
    }

    /// Adds `s`, every byte of it at the places `start..end`.
    #[verus_spec(
        with
            Ghost(source): Ghost<nat>
        requires
            old(self).ok(source),
            start <= end <= source,
            start < source,
            old(self).map@.len() > 0 ==> old(self).map@.last() <= start && old(self).map_end@.last() <= end,
        ensures
            final(self).ok(source),
            final(self).text@ == old(self).text@ + s@,
            final(self).map@.len() > 0 ==> final(self).map@.last() <= start && final(self).map_end@.last() <= end,
            s@.len() > 0 ==> final(self).map_end@.len() > 0 && final(self).map_end@.last() == end,
    )]
    fn push(&mut self, s: &str, start: usize, end: usize) {
        let added = byte_len(s);
        proof! {
            encode_utf8_concat(self.text@, s@);
            if s@.len() > 0 {
                lemma_first(s@);
            }
        }
        self.text.push_str(s);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= added,
                start <= end <= source,
                start < source,
                self.text@ == old(self).text@ + s@,
                self.map@ == old(self).map@ + Seq::new(i as nat, |_j: int| start),
                self.map_end@ == old(self).map_end@ + Seq::new(i as nat, |_j: int| end),
            decreases added - i,
        ))]
        while i < added {
            self.map.push(start);
            self.map_end.push(end);
            proof! {
                assert(self.map@ =~= old(self).map@ + Seq::new((i + 1) as nat, |_j: int| start));
                assert(self.map_end@ =~= old(self).map_end@ + Seq::new((i + 1) as nat, |_j: int| end));
            }
            i += 1;
        }
        proof! {
            lemma_filled(
                old(self).map@,
                old(self).map_end@,
                added as int,
                start,
                end,
                source as int,
            );
        }
    }

    /// Writes `sub` for the name at `found..e` of `from`, characters `k..en`,
    /// which follows what is written: the blanks around it go, with nothing
    /// to write a comma beside it too, and `sub` stands between blanks, none
    /// at the start of the text. Gives where the text goes on, and whether a
    /// blank was written before `sub`.
    #[verus_spec(r =>
        with
            Ghost(k): Ghost<int>,
            Ghost(en): Ghost<int>
        requires
            from.wf(),
            old(self).ok(from.source()),
            old(self).below(from, found as int),
            0 <= k < en <= from.view().len(),
            found == off(from.view(), k),
            e == off(from.view(), en),
        ensures
            final(self).ok(from.source()),
            final(self).text@ == written_at(kept_before(old(self).text@, sub@.len() == 0), sub@),
            r.0 == off(from.view(), behind(old(self).text@, from.view(), en, sub@.len() == 0)),
            en <= behind(old(self).text@, from.view(), en, sub@.len() == 0) <= from.view().len(),
            r.1 == (kept_before(old(self).text@, sub@.len() == 0).len() > 0),
            final(self).below(from, r.0 as int),
    )]
    fn substitute_name(
        &mut self,
        from: &Offsets,
        found: usize,
        e: usize,
        sub: &str,
    ) -> (usize, bool) {
        proof_decl! { let ghost t = from.text@; }
        proof_decl! { let ghost source = from.source(); }
        proof_decl! { let ghost written = self.text@; }
        let b = bytes(from.text.as_str());
        proof! {
            use_type_invariant(from);
            lemma_off_mono(t, k, en);
            lemma_split(t, en);
        }
        let origin0 = from.map[found];
        let origin1 = from.map_end[e - 1];
        proof! {
            assert(origin0 <= from.map_end@[found as int]);
            assert(from.map_end@[found as int] <= from.map_end@[e - 1]);
        }
        proof_with! { Ghost(source) }
        self.trim();
        proof! { assert(self.below(from, found as int)); }
        proof_with! { Ghost(t), Ghost(en) }
        let mut stop = right_edge(b, e);
        let empty = byte_len(sub) == 0;
        proof! {
            if sub@.len() > 0 {
                lemma_first(sub@);
            }
            assert(empty == (sub@.len() == 0));
        }
        if empty {
            proof_decl! { let ghost ec = skip_right(t, en); }
            proof! {
                lemma_split(t, ec);
                lemma_off_end(t);
                if ec < t.len() {
                    lemma_byte_at(t, ec);
                    lemma_off_mono(t, ec, t.len() as int);
                }
                if self.text@.len() > 0 {
                    lemma_scalar(self.text@.last());
                }
            }
            if last_byte(self.text.as_str()) == Some(b',') {
                proof_with! { Ghost(source) }
                self.pop();
                proof! { assert(self.below(from, found as int)); }
            } else if stop < b.len() && b[stop] == b',' {
                stop += 1;
            }
        }
        proof_decl! { let ghost end_at = behind(written, t, en, sub@.len() == 0); }
        proof_decl! { let ghost kept = self.text@; }
        proof! {
            lemma_split(t, end_at);
            assert(kept == kept_before(written, sub@.len() == 0));
            assert(stop == off(t, end_at));
        }
        let lead = !self.text.is_empty();
        proof! { reveal_strlit(" "); }
        if let Some(before) = last_place(&self.map_end) {
            let end = if origin0 > before { origin0 } else { before };
            proof_with! { Ghost(source) }
            self.push(" ", origin0, end);
        }
        proof_with! { Ghost(source) }
        self.push(sub, origin0, origin1);
        proof_with! { Ghost(source) }
        self.push(" ", origin0, origin1);
        proof! {
            assert(self.text@ =~= written_at(kept, sub@));
            lemma_off_mono(t, k, end_at);
            lemma_off_mono(t, en, end_at);
            lemma_off_end(t);
            if end_at < t.len() {
                lemma_off_mono(t, end_at, t.len() as int);
                assert(from.map@[found as int] <= from.map@[stop as int]);
                assert(from.map_end@[e - 1] <= from.map_end@[stop as int]);
            }
        }
        (stop, lead)
    }
}

/// The last byte of `s`.
#[verus_spec(r =>
    ensures
        r is Some <==> s@.len() > 0,
        r matches Some(b) ==> {
            &&& b < 0x80 <==> (s@.last() as u32) < 0x80
            &&& b < 0x80 ==> b as u32 == s@.last() as u32
        },
)]
fn last_byte(s: &str) -> Option<u8> {
    let b = bytes(s);
    proof! {
        lemma_off_end(s@);
        if s@.len() > 0 {
            lemma_byte_before(s@, s@.len() as int);
            lemma_off_mono(s@, 0, s@.len() as int);
            assert(s@.take(0) =~= Seq::<char>::empty());
        } else {
            assert(s@ =~= Seq::<char>::empty());
        }
    }
    if b.is_empty() {
        None
    } else {
        Some(b[b.len() - 1])
    }
}

/// Whether `s` ends in a blank.
#[verus_spec(r => ensures r == (s@.len() > 0 && blank_char(s@.last())))]
fn ends_blank(s: &str) -> bool {
    match last_byte(s) {
        Some(last) => blank_byte(last),
        None => false,
    }
}

/// The last of `places`.
#[verus_spec(r =>
    ensures
        r is Some <==> places@.len() > 0,
        r matches Some(p) ==> p == places@.last(),
)]
fn last_place(places: &[usize]) -> Option<usize> {
    if places.is_empty() {
        None
    } else {
        Some(places[places.len() - 1])
    }
}

/// Whether the name that follows `written` and ends at the byte `e` of the
/// text has a delimiter, or the text's edge, on each side.
#[verus_spec(r =>
    with
        Ghost(t): Ghost<Seq<char>>,
        Ghost(en): Ghost<int>
    requires
        b@ == encode_utf8(t),
        0 <= en <= t.len(),
        e == off(t, en),
    ensures
        r == ((written@.len() == 0 || delimiter_char(written@.last())) && (en >= t.len()
            || delimiter_char(t[en]))),
)]
fn stands(written: &str, b: &[u8], e: usize) -> bool {
    proof! {
        lemma_split(t, en);
        lemma_off_end(t);
        if en < t.len() {
            lemma_byte_at(t, en);
            lemma_off_mono(t, en, t.len() as int);
        }
        if written@.len() > 0 {
            lemma_scalar(written@.last());
        }
    }
    let left = match last_byte(written) {
        Some(last) => delimiter_byte(last),
        None => true,
    };
    left && (e >= b.len() || delimiter_byte(b[e]))
}

/// `end` moved right over blanks.
#[verus_spec(e =>
    with
        Ghost(t): Ghost<Seq<char>>,
        Ghost(j): Ghost<int>
    requires
        b@ == encode_utf8(t),
        0 <= j <= t.len(),
        end == off(t, j),
    ensures
        e == off(t, skip_right(t, j)),
        j <= skip_right(t, j) <= t.len(),
)]
fn right_edge(b: &[u8], end: usize) -> usize {
    let len = b.len();
    let mut e = end;
    proof_decl! { let ghost mut ec = j; }
    proof! {
        lemma_split(t, ec);
        lemma_off_end(t);
        if ec < t.len() {
            lemma_byte_at(t, ec);
            lemma_off_mono(t, ec, t.len() as int);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == encode_utf8(t),
            len == b@.len(),
            0 <= j <= ec <= t.len(),
            e == off(t, ec),
            e <= len,
            e < len <==> ec < t.len(),
            skip_right(t, ec) == skip_right(t, j),
            ec < t.len() ==> (blank_code(b@[e as int]) <==> blank_char(t[ec])),
        ensures
            e == off(t, ec),
            j <= ec <= t.len(),
            skip_right(t, j) == ec,
        decreases len - e,
    ))]
    while e < len && blank_byte(b[e]) {
        proof! {
            lemma_byte_at(t, ec);
        }
        e += 1;
        proof! {
            ec = ec + 1;
            lemma_split(t, ec);
            lemma_off_end(t);
            if ec < t.len() {
                lemma_byte_at(t, ec);
                lemma_off_mono(t, ec, t.len() as int);
            }
        }
    }
    e
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/* The converse: where a pass stops. */
/// Whether Falco's loop from `from` on writes a text longer than `room`
/// bytes: after a replacement the text up to what it wrote, or the result.
pub(crate) open spec fn grew_past(
    t: Seq<char>,
    n: Seq<char>,
    sub: Seq<char>,
    from: int,
    room: int,
) -> bool
    decreases left_to_search(t, from),
    via grew_past_decreases
{
    match find_spec(t, n, from) {
        None => encode_utf8(t).len() > room,
        Some(found) => if stands_alone(t, found, found + n.len()) {
            let (start, end) = bounds(t, found, n.len() as int, sub.len() == 0);
            let next = replaced(t, start, end, sub);
            encode_utf8(written_at(t.take(start), sub)).len() > room || grew_past(
                next,
                n,
                sub,
                start + sub.len() + 2,
                room,
            )
        } else {
            grew_past(t, n, sub, found + 1, room)
        },
    }
}

#[via_fn]
proof fn grew_past_decreases(t: Seq<char>, n: Seq<char>, sub: Seq<char>, from: int, room: int) {
    lemma_find(t, n, from);
    if let Some(found) = find_spec(t, n, from) {
        if stands_alone(t, found, found + n.len()) {
            let (start, end) = bounds(t, found, n.len() as int, sub.len() == 0);
            lemma_bounds(t, found, n.len() as int, sub.len() == 0);
            let r = replaced(t, start, end, sub);
            assert(r.len() == (if start > 0 {
                start + 1
            } else {
                0
            }) + sub.len() + 1 + t.len() - end);
        }
    }
}

/* Byte offsets and the reference's character indices. */

/// The first `n` after `from` is the `k`th character's.
proof fn lemma_find_some(t: Seq<char>, n: Seq<char>, from: int, k: int)
    requires
        n.len() > 0,
        0 <= from <= k <= t.len(),
        bytes_at(encode_utf8(t), encode_utf8(n), off(t, k)),
        forall|p: int|
            off(t, from) <= p < off(t, k) ==> !#[trigger] bytes_at(
                encode_utf8(t),
                encode_utf8(n),
                p,
            ),
    ensures
        find_spec(t, n, from) == Some(k),
    decreases k - from,
{
    lemma_match(t, n, k);
    if from < k {
        lemma_off_mono(t, from, k);
        lemma_match(t, n, from);
        lemma_off_mono(t, from, from + 1);
        lemma_find_some(t, n, from + 1, k);
    }
}

/// No `n` after `from`.
proof fn lemma_find_none(t: Seq<char>, n: Seq<char>, from: int)
    requires
        n.len() > 0,
        0 <= from <= t.len(),
        forall|p: int|
            off(t, from) <= p ==> !#[trigger] bytes_at(encode_utf8(t), encode_utf8(n), p),
    ensures
        find_spec(t, n, from) is None,
    decreases t.len() - from,
{
    if from + n.len() <= t.len() {
        lemma_match(t, n, from);
        lemma_off_mono(t, from, from + 1);
        lemma_find_none(t, n, from + 1);
    }
}

/// What `ceil_boundary` returns.
pub(crate) open spec fn ceiled(b: Seq<u8>, raw: int, q: int) -> bool {
    &&& q <= b.len()
    &&& is_char_boundary(b, q)
    &&& raw >= b.len() ==> q == b.len()
    &&& raw < b.len() ==> raw <= q && forall|p: int|
        raw <= p < q ==> !#[trigger] is_char_boundary(b, p)
}

/// A byte past a character's offset rounds up to the next character's.
proof fn lemma_ceil_next(t: Seq<char>, j: int, q: int)
    requires
        0 <= j < t.len(),
        ceiled(encode_utf8(t), off(t, j) + 1, q),
    ensures
        q == off(t, j + 1),
{
    let b = encode_utf8(t);
    lemma_off_mono(t, j, j + 1);
    lemma_split(t, j + 1);
    assert(off(t, j) < q);
    lemma_next_boundary(t, j, q);
    lemma_offset_boundary(t, j + 1);
    lemma_split(t, j + 1);
}

/// A character's offset rounds to itself.
proof fn lemma_ceil_at(t: Seq<char>, j: int, q: int)
    requires
        0 <= j <= t.len(),
        ceiled(encode_utf8(t), off(t, j), q),
    ensures
        q == off(t, j),
{
    lemma_offset_boundary(t, j);
    lemma_split(t, j);
}

/* The maps. */

/// Non-decreasing.
pub(crate) open spec fn sorted(m: Seq<usize>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < m.len() ==> #[trigger] m[i] <= #[trigger] m[j]
}

/// `map` and `map_end` as long as the text, non-decreasing, and inside the
/// original: each byte starts before the original's end and ends no later.
pub(crate) open spec fn mapped(
    map: Seq<usize>,
    map_end: Seq<usize>,
    len: int,
    source: int,
) -> bool {
    &&& map.len() == len
    &&& map_end.len() == len
    &&& sorted(map)
    &&& sorted(map_end)
    &&& forall|i: int|
        #![trigger map[i]]
        #![trigger map_end[i]]
        0 <= i < len ==> map[i] <= map_end[i] <= source && map[i] < source
}

proof fn lemma_sorted_concat(a: Seq<usize>, b: Seq<usize>)
    requires
        sorted(a),
        sorted(b),
        a.len() > 0 && b.len() > 0 ==> a.last() <= b[0],
    ensures
        sorted(a + b),
{
    let c = a + b;
    assert forall|i: int, j: int| 0 <= i <= j < c.len() implies #[trigger] c[i]
        <= #[trigger] c[j] by {
        if j < a.len() {
        } else if i >= a.len() {
            assert(c[i] == b[i - a.len()] && c[j] == b[j - a.len()]);
        } else {
            assert(c[i] == a[i] && c[j] == b[j - a.len()]);
            assert(a[i] <= a.last());
            assert(b[0] <= b[j - a.len()]);
        }
    }
}

/// Maps with the places `a..b` of other maps after them stay [`mapped`], and
/// none of them passes the place at `b`.
proof fn lemma_appended(
    m: Seq<usize>,
    me: Seq<usize>,
    of: Seq<usize>,
    ofe: Seq<usize>,
    a: int,
    b: int,
    len: int,
    source: int,
)
    requires
        mapped(of, ofe, len, source),
        mapped(m, me, m.len() as int, source),
        0 <= a <= b <= len,
        m.len() > 0 && a < len ==> m.last() <= of[a] && me.last() <= ofe[a],
    ensures
        ({
            let n = m + of.subrange(a, b);
            let ne = me + ofe.subrange(a, b);
            &&& mapped(n, ne, m.len() + b - a, source)
            &&& n.len() > 0 && b < len ==> n.last() <= of[b] && ne.last() <= ofe[b]
        }),
{
    let x = of.subrange(a, b);
    let xe = ofe.subrange(a, b);
    assert(sorted(x));
    assert(sorted(xe));
    lemma_sorted_concat(m, x);
    lemma_sorted_concat(me, xe);
    let n = m + x;
    let ne = me + xe;
    assert forall|i: int| 0 <= i < n.len() implies n[i] <= ne[i] <= source && n[i] < source by {
        if i < m.len() {
            assert(n[i] == m[i] && ne[i] == me[i]);
        } else {
            let j = a + i - m.len();
            assert(n[i] == of[j] && ne[i] == ofe[j]);
        }
    }
    if n.len() > 0 && b < len {
        if b > a {
            assert(n.last() == of[b - 1] && ne.last() == ofe[b - 1]);
        } else {
            assert(n =~= m);
            assert(ne =~= me);
        }
    }
}

/// Maps with `n` bytes at the places `v..w` after them stay [`mapped`].
proof fn lemma_filled(m: Seq<usize>, me: Seq<usize>, n: int, v: usize, w: usize, source: int)
    requires
        mapped(m, me, m.len() as int, source),
        0 <= n,
        v <= w <= source,
        v < source,
        m.len() > 0 ==> m.last() <= v && me.last() <= w,
    ensures
        mapped(
            m + Seq::new(n as nat, |_i: int| v),
            me + Seq::new(n as nat, |_i: int| w),
            m.len() + n,
            source,
        ),
{
    let x = Seq::new(n as nat, |_i: int| v);
    let xe = Seq::new(n as nat, |_i: int| w);
    assert(sorted(x));
    assert(sorted(xe));
    lemma_sorted_concat(m, x);
    lemma_sorted_concat(me, xe);
    let a = m + x;
    let ae = me + xe;
    assert forall|i: int| 0 <= i < a.len() implies a[i] <= ae[i] <= source && a[i] < source by {
        if i < m.len() {
            assert(a[i] == m[i] && ae[i] == me[i]);
        } else {
            assert(a[i] == v && ae[i] == w);
        }
    }
}

/// A blank's code.
pub(crate) open spec fn blank_code(b: u8) -> bool {
    b == 32 || b == 9 || b == 10 || b == 13
}

/* What Falco compiles a list's items as. */

/// Where the list of a name is: the first, and the only one of the lists that
/// [`define`] makes.
spec fn position(held: Seq<Held>, name: Seq<char>) -> Option<int>
    decreases held.len(),
{
    if held.len() == 0 {
        None
    } else {
        match position(held.drop_last(), name) {
            Some(k) => Some(k),
            None => if held.last().name@ == name {
                Some(held.len() - 1)
            } else {
                None
            },
        }
    }
}

proof fn lemma_position_prefix(held: Seq<Held>, name: Seq<char>, n: int)
    requires
        0 <= n <= held.len(),
        position(held.take(n), name) is Some,
    ensures
        position(held, name) == position(held.take(n), name),
    decreases held.len() - n,
{
    if n == held.len() {
        assert(held.take(n) =~= held);
    } else {
        assert(held.take(n + 1).drop_last() =~= held.take(n));
        lemma_position_prefix(held, name, n + 1);
    }
}

/// One item: the items of a list whose index is below `visibility`, as they
/// are written, or itself.
spec fn inlined_item(held: Seq<Held>, visibility: usize, item: String) -> Seq<Seq<char>> {
    match position(held, item@) {
        Some(k) => if held[k].index < visibility {
            texts(held[k].items@)
        } else {
            seq![item@]
        },
        None => seq![item@],
    }
}

/// The items of a list as Falco compiles them.
spec fn inlined(held: Seq<Held>, visibility: usize, items: Seq<String>) -> Seq<Seq<char>>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else {
        inlined(held, visibility, items.drop_last()) + inlined_item(held, visibility, items.last())
    }
}

impl Offsets {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& mapped(
            self.map@,
            self.map_end@,
            encode_utf8(self.text@).len() as int,
            self.source@ as int,
        )
        &&& self.source@ <= usize::MAX
        &&& encode_utf8(self.text@).len() <= usize::MAX
    }

    /// The text.
    spec fn view(self) -> Seq<char> {
        self.text@
    }

    /// Where the byte at `i` starts in the original text; past the end, just
    /// after where the last byte does.
    spec fn first(self, i: int) -> int {
        if i < self.map@.len() {
            self.map@[i] as int
        } else if self.map@.len() > 0 {
            self.map@.last() + 1
        } else {
            0
        }
    }

    /// Where the span `start..end` ends in the original text: where its last
    /// byte does, never before the span starts.
    spec fn last(self, start: int, end: int) -> int {
        let first = self.first(start);
        if start < end <= self.map_end@.len() && self.map_end@[end - 1] > first {
            self.map_end@[end - 1] as int
        } else {
            first
        }
    }

    /// The length of the text before expansion.
    spec fn source(self) -> nat {
        self.source@
    }
}

impl Written {
    /// The maps as long as the text and inside a text of `source` bytes.
    spec fn ok(self, source: nat) -> bool {
        &&& mapped(self.map@, self.map_end@, encode_utf8(self.text@).len() as int, source as int)
        &&& source <= usize::MAX
    }

    /// No place written passes the places of the byte at `at` of `from`.
    spec fn below(self, from: &Offsets, at: int) -> bool {
        self.map@.len() > 0 && 0 <= at < from.map@.len() ==> self.map@.last() <= from.map@[at]
            && self.map_end@.last() <= from.map_end@[at]
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::sysdig::{Definition, DefinitionKind};
    use std::sync::Arc;

    fn list(name: &str, tenants: &[&str]) -> Definition {
        Definition {
            kind: DefinitionKind::List,
            name: name.to_owned(),
            append: false,
            condition: String::new(),
            items: vec!["a".to_owned()],
            tenants: tenants.iter().map(|t| (*t).to_owned()).collect(),
            path: "f".to_owned(),
        }
    }

    fn context(definitions: &Arc<[Definition]>, block: &[&str]) -> Context {
        Context {
            sysdig: true,
            definitions: Some(Arc::clone(definitions)),
            block_tenants: Some(block.iter().map(|t| (*t).to_owned()).collect()),
            configured_tenants: vec!["eu3".to_owned(), "us2".to_owned()],
            ..Context::default()
        }
    }

    fn names(lists: &Lists) -> Vec<&str> {
        (0..lists.len()).filter_map(|i| lists.name(i)).collect()
    }

    /// The expansion of the workspace's lists is kept for the next condition
    /// of the same block (the same entries, the same tenants reached), and
    /// worked out again for a block that reaches other tenants.
    #[test]
    fn the_expansion_is_kept_per_block_and_tenants_reached() {
        let definitions: Arc<[Definition]> = Arc::from(vec![list("ws_eu3_list", &["eu3"])]);
        let eu3 = context(&definitions, &["eu3"]);
        let first = lists_in_order(&eu3);
        assert!(names(&first).contains(&"ws_eu3_list"));
        assert!(Arc::ptr_eq(&first.loaded, &lists_in_order(&eu3).loaded));
        // Other tenants: the list is not theirs, so it is not expanded.
        let us2 = context(&definitions, &["us2"]);
        let other = lists_in_order(&us2);
        assert!(!names(&other).contains(&"ws_eu3_list"));
        // Back to the first: worked out again, the same.
        assert!(names(&lists_in_order(&eu3)).contains(&"ws_eu3_list"));
        // Entries read from another file are other entries.
        let same_text: Arc<[Definition]> = Arc::from(vec![list("ws_eu3_list", &["eu3"])]);
        let again = lists_in_order(&context(&same_text, &["eu3"]));
        assert!(!Arc::ptr_eq(&first.loaded, &again.loaded));
    }

    /// Without entries, the expansion is the one of the defaults and the
    /// block's own lists, kept as well.
    #[test]
    fn a_block_without_entries_keeps_its_expansion() {
        let mut ctx = Context::default();
        ctx.lists.insert("own".to_owned(), vec!["x".to_owned()]);
        let first = lists_in_order(&ctx);
        assert!(Arc::ptr_eq(&first.loaded, &lists_in_order(&ctx).loaded));
        assert!(!reached_tenants(&ctx).iter().any(|_| true));
        let definitions: Arc<[Definition]> = Arc::from(vec![list("l", &["eu3"])]);
        assert_eq!(reached_tenants(&context(&definitions, &["eu3"])), ["eu3"]);
    }

    fn own(lists: &[(&str, &[&str])]) -> Lists {
        let of: Vec<(String, Vec<String>)> = lists
            .iter()
            .map(|(name, items)| {
                let items = items.iter().map(|i| (*i).to_owned()).collect();
                ((*name).to_owned(), items)
            })
            .collect();
        Lists::new(false, &of)
    }

    /// A list sees the lists defined before it: its own name among its items,
    /// or a later list's, is a plain value.
    #[test]
    fn a_list_reads_no_list_it_cannot_see() {
        let lists = own(&[("a", &["a", "b"]), ("b", &["x"])]);
        assert_eq!(lists.names_read(0).collect::<Vec<_>>(), ["a"]);
        let lists = own(&[("x", &["x"])]);
        assert_eq!(lists.read(0), Some(&["x".to_owned()][..]));
    }

    fn compiled(condition: &str, lists: &Lists) -> Option<String> {
        crate::condition_with(condition, lists)
            .ok()
            .map(|(e, _)| e.as_string())
    }

    /// Lists, a condition on them, and what Falco compiles.
    type Case<'c> = (&'c [(&'c str, &'c [&'c str])], &'c str, Option<&'c str>);

    fn holds(cases: &[Case<'_>]) {
        for (lists, condition, expected) in cases {
            assert_eq!(
                compiled(condition, &own(lists)).as_deref(),
                *expected,
                "{condition} with {lists:?}"
            );
        }
    }

    /// Falco writes `, ` before an item only once it has written something,
    /// so the empty items at the start of a list leave nothing. What Falco
    /// 0.45.2 compiles.
    #[test]
    fn the_empty_items_at_the_start_of_a_list_leave_nothing() {
        holds(&[
            // Falco writes `, ` before an item only once it has written
            // something, so the empty items at the start leave nothing.
            (
                &[("L", &["", "bash"])],
                "proc.name in (L)",
                Some("proc.name in (bash)"),
            ),
            (
                &[("L", &["", "", "bash"])],
                "proc.name in (x, L, y)",
                Some("proc.name in (x, bash, y)"),
            ),
            (&[("L", &["a", "", "b"])], "proc.name in (L)", None),
            (&[("L", &["a", ""])], "proc.name in (L)", None),
            (
                &[("L", &["", "a b"])],
                "proc.name in (L)",
                Some("proc.name in (\"a b\")"),
            ),
            (
                &[("L", &["", ""])],
                "proc.name in (x, L, y)",
                Some("proc.name in (x, y)"),
            ),
            (&[("L", &[])], "proc.name in (L)", Some("proc.name in ()")),
            (
                &[("L", &["", ""])],
                "proc.name in (L)",
                Some("proc.name in ()"),
            ),
            // `=` ends a name, as a blank does.
            (&[("L", &["sh"])], "proc.name=L", Some("proc.name = sh")),
        ]);
    }

    /// What Falco 0.45.2 gives as `condition_compiled` (`falco -L`) for these
    /// lists and conditions; `None` where it refuses the rule.
    #[test]
    fn a_condition_is_the_text_falco_compiles() {
        let nested: &[(&str, &[&str])] =
            &[("L1", &["a"]), ("L2", &["L1", "b"]), ("L3", &["L2", "c"])];
        let cases: &[Case<'_>] = &[
            (nested, "proc.name in (L3)", Some("proc.name in (L1, b, c)")),
            (nested, "proc.name in (L2)", Some("proc.name in (a, b)")),
            // Defined again: the list keeps its place, and may name a list
            // defined before its last definition.
            (
                &[("A", &["x"]), ("B", &["y"]), ("A", &["B", "z"])],
                "proc.name in (A)",
                Some("proc.name in (y, z)"),
            ),
            // Appended to, given once more with all its items.
            (
                &[("A", &["x"]), ("B", &["y"]), ("A", &["x", "B"])],
                "proc.name in (A)",
                Some("proc.name in (x, y)"),
            ),
            (
                &[("A", &["a"]), ("A", &["a", "A"])],
                "proc.name in (A)",
                Some("proc.name in (a, a, A)"),
            ),
            // A list defined later is resolved in the text, after this one.
            (
                &[("P", &["Q", "z"]), ("Q", &["q"])],
                "proc.name in (P)",
                Some("proc.name in (q, z)"),
            ),
            (
                &[("L", &["x", "y"])],
                "proc.name = \"a L b\"",
                Some("proc.name = \"a x, y b\""),
            ),
            (
                &[("L", &["x", "y"])],
                "proc.name in (\"L\", z)",
                Some("proc.name in (L, z)"),
            ),
            (
                &[("L", &["cat,sh"])],
                "proc.name in (L)",
                Some("proc.name in (cat, sh)"),
            ),
            (
                &[("L", &["\"a\\\"b\""])],
                "proc.name in (L)",
                Some("proc.name in (\"a\\\"b\")"),
            ),
            (
                &[("one", &["sh"])],
                "proc.name in one",
                Some("proc.name in sh"),
            ),
            (&[("two", &["sh", "bash"])], "proc.name in two", None),
            (&[("none", &[])], "proc.name in none", None),
            (
                &[("none", &[])],
                "proc.name in (a, none, b)",
                Some("proc.name in (a, b)"),
            ),
            (&[("L", &["a)b"])], "proc.name in (L)", None),
            (
                &[("L", &["val(proc.pname)"])],
                "proc.name = L",
                Some("proc.name = val(proc.pname)"),
            ),
        ];
        holds(cases);
        // A list is replaced before a macro of its name is looked for.
        assert_eq!(
            compiled("m", &own(&[("m", &["sh"])])).as_deref(),
            Some("sh")
        );
    }

    /// Every place is in the text as written: what an expansion wrote has the
    /// place of the name, and so has a refusal in it.
    #[test]
    fn places_are_in_the_text_as_written() {
        let lists = own(&[("L", &["aaaa", "bbbb"]), ("bad", &["a)b"])]);
        let source = "proc.name in (L) and evt.num = 1";
        let (expr::Expr::And(parts, _), 0) = crate::condition_with(source, &lists).unwrap() else {
            panic!("a chain")
        };
        let text = |s: expr::Span| source.get(s.start..s.end).unwrap().trim();
        assert_eq!(text(parts[0].span()), "proc.name in (L)");
        assert_eq!(text(parts[1].span()), "evt.num = 1");
        let expr::Expr::Binary { right, .. } = &parts[0] else {
            panic!("a comparison")
        };
        let expr::Expr::List(items, _) = &**right else {
            panic!("a list")
        };
        assert_eq!(items.len(), 2);
        for (_, span) in items {
            assert_eq!(text(*span), "L");
        }
        // A tuning's fragment: the places are `shift` further on.
        let fragment = "and proc.name in (L) and evt.num = 1";
        let (ast, shift) = crate::condition_with(fragment, &lists).unwrap();
        assert_eq!(shift, TUNED.len() + 1);
        let expr::Expr::And(parts, whole) = ast else {
            panic!("a chain")
        };
        assert_eq!((whole.start, whole.end), (0, fragment.len() + shift));
        let last = parts.last().unwrap().span();
        assert_eq!(
            fragment.get(last.start - shift..last.end - shift),
            Some("evt.num = 1")
        );
        let refused = crate::condition_with("evt.num = 1 and proc.name in (bad)", &lists);
        let at = refused.unwrap_err().offset;
        assert_eq!(at, "evt.num = 1 and proc.name in (".len());
    }

    /// Each list names the next twice, so the text doubles at each: the
    /// expansion stops at opentide's limits and says so.
    #[test]
    fn an_expansion_that_doubles_stops() {
        let lists: Vec<(String, Vec<String>)> = (0..60)
            .map(|i| {
                let next = format!("l{}", i + 1);
                (format!("l{i}"), vec![next.clone(), next])
            })
            .collect();
        let lists = Lists::new(false, &lists);
        let error = crate::condition_with("proc.name in (l0)", &lists).unwrap_err();
        assert_eq!(error.message, TOO_LONG);
        // One list, too long by itself, and by what it takes from another.
        let long = vec!["x".repeat(1000); 9000];
        let lists = Lists::new(false, &[("long".to_owned(), long.clone())]);
        assert!(crate::condition_with("proc.name in (long)", &lists).is_err());
        let lists = Lists::new(
            false,
            &[
                ("long".to_owned(), long),
                ("all".to_owned(), vec!["long".to_owned()]),
            ],
        );
        assert!(crate::condition_with("proc.name in (all)", &lists).is_err());
        assert!(crate::condition_with("proc.name in (other)", &lists).is_ok());
    }

    /// Falco 0.45.2 loads these: the limits are past them.
    #[test]
    fn long_expansions_falco_loads_are_read() {
        // A default list, 1200 times in one condition.
        let condition = vec!["proc.name in (shell_binaries)"; 1200].join(" or ");
        assert!(crate::condition_with(&condition, &Lists::new(true, &[])).is_ok());
        // One list of 100,000 items.
        let items: Vec<String> = (0..100_000).map(|i| format!("binary{i:05}")).collect();
        let lists = Lists::new(false, &[("big".to_owned(), items)]);
        let (ast, _) = crate::condition_with("proc.name in (big)", &lists).unwrap();
        let expr::Expr::Binary { right, .. } = ast else {
            panic!("a comparison")
        };
        let expr::Expr::List(values, _) = *right else {
            panic!("a list")
        };
        assert_eq!(values.len(), 100_000);
    }

    /// A rule's list sees the default lists: it is defined after them.
    #[test]
    fn a_rules_list_names_a_default_list() {
        let lists = Lists::new(
            true,
            &[("mine".to_owned(), vec!["shell_binaries".to_owned()])],
        );
        let text = compiled("proc.name in (mine)", &lists).unwrap();
        assert!(text.contains("bash"), "{text}");
        assert!(!text.contains("shell_binaries"), "{text}");
    }

    /// The lists read are those replaced in the text and those whose items they
    /// take; the default rules' come first.
    #[test]
    fn the_lists_read_are_named() {
        let lists = Lists::new(
            true,
            &[
                ("inner".to_owned(), vec!["a".to_owned()]),
                ("outer".to_owned(), vec!["inner".to_owned()]),
                ("unused".to_owned(), vec!["b".to_owned()]),
            ],
        );
        let condition = "proc.name in (outer, shell_binaries)";
        let (_, _, read) = crate::condition_and_lists(condition, &lists).unwrap();
        assert_eq!(read, ["shell_binaries", "outer", "inner"]);
        assert!(Arc::ptr_eq(
            &Lists::new(true, &[]).loaded,
            &Lists::new(true, &[]).loaded
        ));
    }
}
