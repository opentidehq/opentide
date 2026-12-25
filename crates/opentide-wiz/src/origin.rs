//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md, "Source of a path", and Verification V9.
//!
//! A raw record path is read by its source's record. [`path_origin`] warns exactly when no
//! `origin` `equals` of the leaf's context names a source, or they allow some origin and
//! every origin they allow has a published record that lacks the path's first name. The records are `raw-records.json`,
//! compiled into the catalogue. A first name written with an escape is not read.
#![expect(
    clippy::byte_char_slices,
    clippy::collapsible_if,
    reason = "the proved form: Verus has no specification of what the lint asks for"
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::filter::listed;
use crate::filter::{Catalogue, Record, Value, bytes_eq, contains};
use crate::never::{Cond, Op, val, vals};
#[cfg(verus_keep_ghost)]
use crate::never::{val_at, vals_of};
#[cfg(verus_keep_ghost)]
use crate::path::{name_end, name_first};
use crate::path::{name_stop, starts_name};

/// Whether `c` is an `origin` `equals`.
#[verus_spec(r => ensures r == is_origin(*c))]
fn origin_cond(c: &Cond<'_>) -> bool {
    let name = [b'o', b'r', b'i', b'g', b'i', b'n'];
    proof! { assert(name@ =~= origin_name()); }
    c.group == 0 && matches!(c.op, Op::Equals) && c.path.is_empty() && bytes_eq(c.name, &name)
}

/// Whether the `equals` at node `v` lists `origin`.
#[verus_spec(r => ensures r == lists(tree@, v as int, origin@))]
fn lists_origin(tree: &[Value], v: usize, origin: &[u8]) -> bool {
    let items = vals(tree, v);
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= items@.len(),
            items@ == vals_of(tree@, v as int),
            forall|k: int| 0 <= k < j ==> !is_text(#[trigger] val_at(tree@, items@[k]), origin@),
        decreases items@.len() - j,
    ))]
    while j < items.len() {
        if let Value::String(s) = val(tree, items[j]) {
            if bytes_eq(s.as_slice(), origin) {
                return true;
            }
        }
        j += 1;
    }
    false
}

/// Whether every `origin` `equals` of the context lists `origin`.
#[verus_spec(r => ensures r == allowed(tree@, ctx@, origin@))]
fn is_allowed(tree: &[Value], ctx: &[Cond<'_>], origin: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ctx@.len(),
            forall|k: int| 0 <= k < i && is_origin(#[trigger] ctx@[k])
                ==> lists(tree@, ctx@[k].value as int, origin@),
        decreases ctx@.len() - i,
    ))]
    while i < ctx.len() {
        if origin_cond(&ctx[i]) && !lists_origin(tree, ctx[i].value, origin) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `origin` has a published record, none of whose records has the field `name`.
#[verus_spec(r => ensures r == lacks(records@, origin@, name@))]
fn record_lacks(records: &[Record], origin: &[u8], name: &[u8]) -> bool {
    let mut found = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= records@.len(),
            found == exists|k: int| 0 <= k < i && listed((#[trigger] records@[k]).origins@, origin@),
            forall|k: int| 0 <= k < i && listed((#[trigger] records@[k]).origins@, origin@)
                ==> !listed(records@[k].fields@, name@),
        decreases records@.len() - i,
    ))]
    while i < records.len() {
        if contains(records[i].origins.as_slice(), origin) {
            if contains(records[i].fields.as_slice(), name) {
                return false;
            }
            found = true;
        }
        i += 1;
    }
    found
}

/// Whether the path goes on at `i` as after a whole segment: it ends, or `.` or `[`.
#[verus_spec(r => ensures r == bounded(p@, i as int))]
fn is_bounded(p: &[u8], i: usize) -> bool {
    i >= p.len() || p[i] == b'.' || p[i] == b'['
}

/// The path's first name: `$.name` or `$['name']`, as the bytes from and to.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> first_name(p@) == Some((n.0 as int, n.1 as int)) && n.0 <= n.1 <= p@.len(),
        r is None ==> first_name(p@) is None,
)]
fn name_of(p: &[u8]) -> Option<(usize, usize)> {
    if p.len() < 3 || p[0] != b'$' {
        return None;
    }
    if p[1] == b'.' {
        if !starts_name(p[2]) {
            return None;
        }
        let i = name_stop(p, 3);
        return if is_bounded(p, i) { Some((2, i)) } else { None };
    }
    let quote = p[2];
    if p[1] != b'[' || !(quote == b'\'' || quote == b'"') {
        return None;
    }
    let mut i = 3;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            3 <= i <= p@.len(),
            quote_stop(p@, 3, quote) == quote_stop(p@, i as int, quote),
        decreases p@.len() - i,
    ))]
    while i < p.len() && p[i] != quote && p[i] != b'\\' && p[i] >= 0x20 {
        i += 1;
    }
    if i < p.len() && p[i] == quote && i + 1 < p.len() && p[i + 1] == b']' && is_bounded(p, i + 2) {
        Some((3, i))
    } else {
        None
    }
}

/// Whether to warn `wiz_filter_path_origin` for the path in this context (V9).
#[must_use]
#[verus_spec(r => ensures r == origin_warns(tree@, *c, ctx@, path@))]
pub(crate) fn path_origin(tree: &[Value], c: &Catalogue, ctx: &[Cond<'_>], path: &[u8]) -> bool {
    let mut first = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first <= ctx@.len(),
            forall|k: int| 0 <= k < first ==> !is_origin(#[trigger] ctx@[k]),
        decreases ctx@.len() - first,
    ))]
    while first < ctx.len() && !origin_cond(&ctx[first]) {
        first += 1;
    }
    if first == ctx.len() {
        return true;
    }
    let Some((from, to)) = name_of(path) else {
        return false;
    };
    let name = vstd::slice::slice_subrange(path, from, to);
    let items = vals(tree, ctx[first].value);
    let mut some = false;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first < ctx@.len(),
            is_origin(ctx@[first as int]),
            first_name(path@) == Some((from as int, to as int)),
            name@ == path@.subrange(from as int, to as int),
            items@ == vals_of(tree@, ctx@[first as int].value as int),
            j <= items@.len(),
            forall|k: int| 0 <= k < j ==> fine(tree@, *c, ctx@, #[trigger] val_at(tree@, items@[k]), name@),
            some ==> exists|o: Seq<u8>| #[trigger] allowed(tree@, ctx@, o),
            !some ==> forall|k: int| 0 <= k < j ==> !kept(tree@, ctx@, #[trigger] val_at(tree@, items@[k])),
        decreases items@.len() - j,
    ))]
    while j < items.len() {
        if let Value::String(origin) = val(tree, items[j]) {
            if is_allowed(tree, ctx, origin.as_slice()) {
                proof! { assert(allowed(tree@, ctx@, origin@)); }
                some = true;
                if !record_lacks(c.records.as_slice(), origin.as_slice(), name) {
                    proof! {
                        assert(!fine(tree@, *c, ctx@, val_at(tree@, items@[j as int]), name@));
                        lemma_not_all(tree@, *c, ctx@, path@, first as int, j as int);
                    }
                    return false;
                }
            }
        }
        j += 1;
    }
    proof! {
        if some {
            lemma_all(tree@, *c, ctx@, path@, first as int);
        } else {
            lemma_none(tree@, *c, ctx@, path@, first as int);
        }
    }
    some
}

verus! {

/// `origin`.
pub open spec fn origin_name() -> Seq<u8> {
    seq![111u8, 114u8, 105u8, 103u8, 105u8, 110u8]
}

/// An `equals` of the `origin` key.
pub open spec fn is_origin(c: Cond<'_>) -> bool {
    c.group == 0 && c.op == Op::Equals && c.path@.len() == 0 && c.name@ == origin_name()
}

/// The value is the string `s`.
pub open spec fn is_text(v: Value, s: Seq<u8>) -> bool {
    v matches Value::String(t) && t@ == s
}

/// The `equals` at node `v` lists `origin`.
pub open spec fn lists(tree: Seq<Value>, v: int, origin: Seq<u8>) -> bool {
    exists|k: int|
        0 <= k < vals_of(tree, v).len() && is_text(
            #[trigger] val_at(tree, vals_of(tree, v)[k]),
            origin,
        )
}

/// Every `origin` `equals` of the context lists `origin`.
pub open spec fn allowed(tree: Seq<Value>, ctx: Seq<Cond<'_>>, origin: Seq<u8>) -> bool {
    forall|k: int|
        0 <= k < ctx.len() && is_origin(#[trigger] ctx[k]) ==> lists(
            tree,
            ctx[k].value as int,
            origin,
        )
}

/// The origin has a published record, and no record of it has the field.
pub open spec fn lacks(records: Seq<Record>, origin: Seq<u8>, name: Seq<u8>) -> bool {
    &&& exists|k: int|
        0 <= k < records.len() && listed((#[trigger] records[k]).origins@, origin)
    &&& forall|k: int|
        0 <= k < records.len() && listed((#[trigger] records[k]).origins@, origin) ==> !listed(
            records[k].fields@,
            name,
        )
}

/// A value of an `origin` list that names an origin the context allows.
pub open spec fn kept(tree: Seq<Value>, ctx: Seq<Cond<'_>>, v: Value) -> bool {
    v matches Value::String(o) && allowed(tree, ctx, o@)
}

/// A value of an `origin` list that does not stand against the warning.
pub open spec fn fine(
    tree: Seq<Value>,
    c: Catalogue,
    ctx: Seq<Cond<'_>>,
    v: Value,
    name: Seq<u8>,
) -> bool {
    v matches Value::String(o) ==> allowed(tree, ctx, o@) ==> lacks(c.records@, o@, name)
}

/// The path ends at `i`, or `.` or `[` follows.
pub open spec fn bounded(p: Seq<u8>, i: int) -> bool {
    i >= p.len() || (0 <= i && (p[i] == 46u8 || p[i] == 91u8))
}

/// Where a quoted name from `i` stops: its quote, a `\`, a control character or the end.
pub open spec fn quote_stop(p: Seq<u8>, i: int, quote: u8) -> int
    decreases p.len() - i,
{
    if 0 <= i < p.len() && p[i] != quote && p[i] != 92u8 && p[i] >= 32 {
        quote_stop(p, i + 1, quote)
    } else {
        i
    }
}

/// The first name of a path: `$.name` or `$['name']` with no escape.
pub open spec fn first_name(p: Seq<u8>) -> Option<(int, int)> {
    if p.len() < 3 || p[0] != 36u8 {
        None
    } else if p[1] == 46u8 {
        if name_first(p[2]) && bounded(p, name_end(p, 3)) {
            Some((2int, name_end(p, 3)))
        } else {
            None
        }
    } else if p[1] == 91u8 && (p[2] == 39u8 || p[2] == 34u8) {
        let i = quote_stop(p, 3, p[2]);
        if i < p.len() && p[i] == p[2] && i + 1 < p.len() && p[i + 1] == 93u8 && bounded(p, i + 2) {
            Some((3int, i))
        } else {
            None
        }
    } else {
        None
    }
}

/// The two cases of "Source of a path": no `origin` `equals`; or the origins they all
/// allow, when there is one, each have a published record without the path's first name.
pub open spec fn origin_warns(
    tree: Seq<Value>,
    c: Catalogue,
    ctx: Seq<Cond<'_>>,
    path: Seq<u8>,
) -> bool {
    ||| forall|k: int| 0 <= k < ctx.len() ==> !is_origin(#[trigger] ctx[k])
    ||| {
        &&& first_name(path) matches Some(n)
        &&& exists|o: Seq<u8>| #[trigger] allowed(tree, ctx, o)
        &&& forall|o: Seq<u8>|
            #[trigger] allowed(tree, ctx, o) ==> lacks(c.records@, o, path.subrange(n.0, n.1))
    }
}

proof fn lemma_not_all(
    tree: Seq<Value>,
    c: Catalogue,
    ctx: Seq<Cond<'_>>,
    path: Seq<u8>,
    first: int,
    j: int,
)
    requires
        0 <= first < ctx.len(),
        is_origin(ctx[first]),
        first_name(path) is Some,
        0 <= j < vals_of(tree, ctx[first].value as int).len(),
        !fine(
            tree,
            c,
            ctx,
            val_at(tree, vals_of(tree, ctx[first].value as int)[j]),
            path.subrange(first_name(path)->Some_0.0, first_name(path)->Some_0.1),
        ),
    ensures
        !origin_warns(tree, c, ctx, path),
{
    let v = val_at(tree, vals_of(tree, ctx[first].value as int)[j]);
    match v {
        Value::String(o) => {
            assert(allowed(tree, ctx, o@));
        },
        _ => {},
    }
}

proof fn lemma_all(
    tree: Seq<Value>,
    c: Catalogue,
    ctx: Seq<Cond<'_>>,
    path: Seq<u8>,
    first: int,
)
    requires
        0 <= first < ctx.len(),
        is_origin(ctx[first]),
        first_name(path) is Some,
        forall|k: int|
            0 <= k < vals_of(tree, ctx[first].value as int).len() ==> fine(
                tree,
                c,
                ctx,
                #[trigger] val_at(tree, vals_of(tree, ctx[first].value as int)[k]),
                path.subrange(first_name(path)->Some_0.0, first_name(path)->Some_0.1),
            ),
        exists|o: Seq<u8>| #[trigger] allowed(tree, ctx, o),
    ensures
        origin_warns(tree, c, ctx, path),
{
    let n = first_name(path)->Some_0;
    assert forall|o: Seq<u8>| #[trigger] allowed(tree, ctx, o) implies lacks(
        c.records@,
        o,
        path.subrange(n.0, n.1),
    ) by {
        let v = ctx[first].value as int;
        assert(lists(tree, v, o));
        let k = choose|k: int|
            0 <= k < vals_of(tree, v).len() && is_text(
                #[trigger] val_at(tree, vals_of(tree, v)[k]),
                o,
            );
        assert(fine(tree, c, ctx, val_at(tree, vals_of(tree, v)[k]), path.subrange(n.0, n.1)));
    }
}

proof fn lemma_none(
    tree: Seq<Value>,
    c: Catalogue,
    ctx: Seq<Cond<'_>>,
    path: Seq<u8>,
    first: int,
)
    requires
        0 <= first < ctx.len(),
        is_origin(ctx[first]),
        forall|k: int|
            0 <= k < vals_of(tree, ctx[first].value as int).len() ==> !kept(
                tree,
                ctx,
                #[trigger] val_at(tree, vals_of(tree, ctx[first].value as int)[k]),
            ),
    ensures
        !origin_warns(tree, c, ctx, path),
{
    assert forall|o: Seq<u8>| !#[trigger] allowed(tree, ctx, o) by {
        if allowed(tree, ctx, o) {
            let v = ctx[first].value as int;
            assert(lists(tree, v, o));
            let k = choose|k: int|
                0 <= k < vals_of(tree, v).len() && is_text(
                    #[trigger] val_at(tree, vals_of(tree, v)[k]),
                    o,
                );
            assert(kept(tree, ctx, val_at(tree, vals_of(tree, v)[k])));
        }
    }
}

} // verus!
