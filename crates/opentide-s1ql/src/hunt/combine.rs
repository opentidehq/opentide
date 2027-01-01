//! What puts rows together: `join`, `union`, and the tables of `lookup` and
//! `dataset`.
//!
//! Verus: what decides is proved; what reads a `rowan` tree answers above its function

use std::collections::HashSet;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::context::is_among;
use super::context::{Cx, Kind, has_text};
use super::read::{MOST_QUERIES, Made, closed, pipeline, unsupported};
use super::{Branch, Does, Given, How, Hunt, Join, Keeps, Key, Lookup, Unread};
use crate::ast;
use crate::reading::{MOST_LEVELS, Part, field_name, part, spanned, strip, unescape, unquote};
use crate::syntax::{SyntaxKind as K, SyntaxToken};

/// The text a token names something by, quoted or not.
pub(super) fn named(token: &SyntaxToken) -> String {
    unquote(token).unwrap_or_else(|| unescape(token.text().trim_matches('`')))
}

/// The name a lookup, a dataset or a table to save is given.
pub(super) fn source_text(of: &ast::SourceName) -> String {
    of.string_token()
        .or_else(|| of.raw_string_token())
        .or_else(|| of.triple_string_token())
        .and_then(|token| unquote(&token))
        .unwrap_or_else(|| of.syntax().text().to_string().trim().to_owned())
}

/// The names that the commands read, up to the first that sets the columns.
pub(super) fn read_columns(stages: &[ast::Stage]) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = HashSet::new();
    for stage in stages {
        for node in stage.syntax().descendants() {
            if let Some(field) = ast::Field::cast(node)
                && let Some(name) = field_name(&field)
                && !name.starts_with('$')
                && seen.insert(name.clone())
            {
                names.push(name);
            }
        }
        if matches!(
            stage,
            ast::Stage::ColumnsStage(_) | ast::Stage::GroupStage(_) | ast::Stage::TopStage(_)
        ) {
            break;
        }
    }
    names
}

/// `lookup a, b from table by key = field`.
// unproved(library): it reads a `rowan` tree or the catalogue
pub(super) fn lookup(
    cx: &mut Cx,
    of: &ast::LookupStage,
    at: ByteSpan,
    columns: &mut Option<Vec<String>>,
) -> Result<Does, Unread> {
    let mut taken = Vec::new();
    for one in of.lookup_columns() {
        // `name=column`: the typed node's two tokens are of the same kinds.
        let tokens: Vec<SyntaxToken> = one
            .syntax()
            .children_with_tokens()
            .filter_map(NodeOrToken::into_token)
            .filter(|token| {
                matches!(
                    token.kind(),
                    K::IDENT | K::BACKTICK_NAME | K::STRING | K::RAW_STRING | K::TRIPLE_STRING
                )
            })
            .collect();
        let (Some(name), Some(column)) = (tokens.first(), tokens.last()) else {
            return Err(unsupported("lookup"));
        };
        let name = named(name);
        if name.starts_with('$') {
            return Err(unsupported("lookup"));
        }
        taken.push((named(column), name));
    }
    let table = of
        .source_name()
        .map(|name| source_text(&name))
        .ok_or(unsupported("lookup"))?;
    let by = lookup_keys(cx, of, at).ok_or(unsupported("lookup"))?;
    for (_, name) in &taken {
        if let Some(columns) = columns
            && !columns.contains(name)
        {
            columns.push(name.clone());
        }
        cx.scope.defines(name, None);
    }
    cx.scope.nulls = true;
    Ok(Does::Lookup(Lookup { table, taken, by }))
}

/// The keys of a `lookup`: each column of the table, how it is compared, and the value
/// of the row, else its column of the same name. `None` where there is no key, two
/// ranges, or a mode that is not read.
// unproved(library): it reads a `rowan` tree or the catalogue
fn lookup_keys(cx: &mut Cx, of: &ast::LookupStage, at: ByteSpan) -> Option<Vec<Key>> {
    let mut keys: Vec<Key> = Vec::new();
    for key in of.lookup_by().into_iter().flat_map(|by| by.lookup_keys()) {
        let column = key.column().map(|c| named(&c))?;
        let modifier = key
            .lookup_modifier_token()
            .map(|token| token.text().trim_start_matches(':').to_ascii_lowercase());
        let how = match (key.operator().map(|o| o.kind()), modifier.as_deref()) {
            (Some(K::EQ_ANYCASE), None) | (_, Some("anycase")) => How::Anycase,
            (_, Some("wildcard")) => How::Wildcard,
            (_, Some("cidr")) => How::Cidr,
            (_, None) => How::Exact,
            _ => return None,
        };
        let value = match key.value() {
            Some(value) => part(&value, MOST_LEVELS, cx),
            None => Part {
                at,
                says: cx.name(column.clone(), at, MOST_LEVELS),
            },
        };
        keys.push(Key { column, how, value });
    }
    let ranges = keys.iter().filter(|key| key.how == How::Cidr).count();
    let unnamed = keys.iter().any(|key| key.column.is_empty());
    (!unnamed && !keys.is_empty() && ranges <= 1).then_some(keys)
}

/// A query of a `join` or a `union` as it is put with the others.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
struct Query {
    name: Option<String>,
    hunt: Hunt,
    columns: Vec<Given>,
    /// What each column is known to hold, by its name after.
    kinds: Kinds,
}

type Kinds = Vec<(String, Option<Kind>)>;

verus! {

/// What the first entry of a name says, and nothing where there is none.
spec fn first_kind(kinds: Seq<(String, Option<Kind>)>, name: Seq<char>) -> Option<Kind>
    decreases kinds.len(),
{
    if kinds.len() == 0 {
        None
    } else if kinds[0].0@ == name {
        kinds[0].1
    } else {
        first_kind(kinds.skip(1), name)
    }
}

/// Whether one of some columns has this name after.
spec fn gives_name(columns: Seq<Given>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).name@ == name
}

/// Whether an entry of this name is a time.
spec fn timed(kinds: Seq<(String, Option<Kind>)>, name: Seq<char>) -> bool {
    exists|i: int|
        0 <= i < kinds.len() && (#[trigger] kinds[i]).0@ == name && kinds[i].1 == Some(Kind::Time)
}

/// An entry with a time of this name as the number it is.
spec fn untimed_entry(entry: (String, Option<Kind>), name: Seq<char>) -> (String, Option<Kind>) {
    if entry.0@ == name && entry.1 == Some(Kind::Time) {
        (entry.0, Some(Kind::Number))
    } else {
        entry
    }
}

/// The kinds with each time of this name a number.
spec fn untimed_kinds(kinds: Seq<(String, Option<Kind>)>, name: Seq<char>) -> Seq<
    (String, Option<Kind>),
> {
    kinds.map_values(|entry: (String, Option<Kind>)| untimed_entry(entry, name))
}

/// The columns, each of this name counted where `was` says that a time of it was one.
spec fn untimed_columns(columns: Seq<Given>, name: Seq<char>, was: bool) -> Seq<Given> {
    columns.map_values(
        |given: Given| Given { counted: given.counted || (was && given.name@ == name), ..given },
    )
}

} // verus!
#[verus_verify]
impl Query {
    /// What the first entry of this name says the column holds.
    #[verus_spec(r => ensures r == first_kind(self.kinds@, column@))]
    fn kind(&self, column: &str) -> Option<Kind> {
        let mut i = 0;
        proof! { assert(self.kinds@.skip(0) =~= self.kinds@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.kinds@.len(),
                first_kind(self.kinds@, column@)
                    == first_kind(self.kinds@.skip(i as int), column@),
            decreases self.kinds@.len() - i,
        ))]
        while i < self.kinds.len() {
            proof! {
                assert(self.kinds@.skip(i as int)[0] == self.kinds@[i as int]);
                assert(self.kinds@.skip(i as int).skip(1) =~= self.kinds@.skip(i + 1));
            }
            if self.kinds[i].0.as_str() == column {
                return self.kinds[i].1;
            }
            i += 1;
        }
        None
    }

    /// Whether one of its columns has this name after.
    #[verus_spec(r => ensures r == gives_name(self.columns@, column@))]
    fn has(&self, column: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.columns@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.columns@[k]).name@ != column@,
            decreases self.columns@.len() - i,
        ))]
        while i < self.columns.len() {
            if self.columns[i].name.as_str() == column {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Makes a column that is a time the number it is.
    #[verus_spec(
        ensures
            final(self).name == old(self).name,
            final(self).hunt == old(self).hunt,
            final(self).kinds@ == untimed_kinds(old(self).kinds@, column@),
            final(self).columns@ == untimed_columns(
                old(self).columns@,
                column@,
                timed(old(self).kinds@, column@),
            ),
    )]
    fn untimed(&mut self, column: &str) {
        proof_decl! {
            let ghost kinds = self.kinds@;
            let ghost columns = self.columns@;
            let ghost mut was = false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= kinds.len(),
                self.name == old(self).name,
                self.hunt == old(self).hunt,
                self.kinds@.len() == kinds.len(),
                self.columns@.len() == columns.len(),
                forall|k: int|
                    0 <= k < i ==> #[trigger] self.kinds@[k] == untimed_entry(kinds[k], column@),
                forall|k: int| i <= k < kinds.len() ==> #[trigger] self.kinds@[k] == kinds[k],
                was <==> exists|k: int|
                    0 <= k < i && (#[trigger] kinds[k]).0@ == column@
                        && kinds[k].1 == Some(Kind::Time),
                forall|k: int|
                    0 <= k < columns.len() ==> #[trigger] self.columns@[k]
                        == untimed_columns(columns, column@, was)[k],
            decreases kinds.len() - i,
        ))]
        while i < self.kinds.len() {
            if self.kinds[i].0.as_str() == column && matches!(self.kinds[i].1, Some(Kind::Time)) {
                self.kinds[i].1 = Some(Kind::Number);
                let mut j = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        j <= columns.len(),
                        self.name == old(self).name,
                        self.hunt == old(self).hunt,
                        self.columns@.len() == columns.len(),
                        self.kinds@.len() == kinds.len(),
                        forall|k: int|
                            0 <= k <= i ==> #[trigger] self.kinds@[k]
                                == untimed_entry(kinds[k], column@),
                        forall|k: int|
                            i < k < kinds.len() ==> #[trigger] self.kinds@[k] == kinds[k],
                        forall|k: int|
                            0 <= k < j ==> #[trigger] self.columns@[k]
                                == untimed_columns(columns, column@, true)[k],
                        forall|k: int|
                            j <= k < columns.len() ==> #[trigger] self.columns@[k]
                                == untimed_columns(columns, column@, was)[k],
                    decreases columns.len() - j,
                ))]
                while j < self.columns.len() {
                    let same = self.columns[j].name.as_str() == column;
                    self.columns[j].counted = self.columns[j].counted || same;
                    j += 1;
                }
                proof! { was = true; }
            }
            i += 1;
        }
        proof! {
            assert(was == timed(kinds, column@));
            assert(self.kinds@ =~= untimed_kinds(kinds, column@));
            assert(self.columns@ =~= untimed_columns(columns, column@, was));
        }
    }

    /// One more column, which is not counted.
    #[verus_spec(
        ensures
            final(self).name == old(self).name,
            final(self).hunt == old(self).hunt,
            final(self).columns@.len() == old(self).columns@.len() + 1,
            final(self).columns@.drop_last() == old(self).columns@,
            final(self).columns@.last().from@ == from@,
            final(self).columns@.last().name@ == name@,
            !final(self).columns@.last().counted,
            final(self).kinds@.len() == old(self).kinds@.len() + 1,
            final(self).kinds@.drop_last() == old(self).kinds@,
            final(self).kinds@.last().0@ == name@,
            final(self).kinds@.last().1 == kind,
    )]
    fn gives(&mut self, from: &str, name: &str, kind: Option<Kind>) {
        self.columns.push(Given {
            from: from.to_owned(),
            name: name.to_owned(),
            counted: false,
        });
        self.kinds.push((name.to_owned(), kind));
        proof! {
            assert(self.columns@.drop_last() =~= old(self).columns@);
            assert(self.kinds@.drop_last() =~= old(self).kinds@);
        }
    }

    fn branch(self) -> Branch {
        Branch {
            hunt: self.hunt,
            columns: self.columns,
        }
    }
}

verus! {

/// Whether the entry at a place is before `(q, e)`, in the order of the queries and of the
/// entries of each.
spec fn before(queries: Seq<Query>, q: int, e: int, a: int, b: int) -> bool {
    &&& 0 <= a < queries.len()
    &&& 0 <= b < queries[a].kinds@.len()
    &&& a < q || (a == q && b < e)
}

/// Whether an entry before `(q, e)` has this name.
spec fn met(queries: Seq<Query>, q: int, e: int, name: Seq<char>) -> bool {
    exists|a: int, b: int| #[trigger] before(queries, q, e, a, b) && queries[a].kinds@[b].0@ == name
}

/// Whether every entry of this name before `(q, e)` says this kind.
spec fn all_say(queries: Seq<Query>, q: int, e: int, name: Seq<char>, kind: Kind) -> bool {
    forall|a: int, b: int| #[trigger]
        before(queries, q, e, a, b) && queries[a].kinds@[b].0@ == name ==> queries[a].kinds@[b].1
            == Some(kind)
}

/// Whether one of some entries has this name.
spec fn has_entry(kinds: Seq<(String, Option<Kind>)>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < kinds.len() && (#[trigger] kinds[i]).0@ == name
}

/// `found` is what the entries before `(q, e)` agree on.
spec fn summed(found: Seq<(String, Option<Kind>)>, queries: Seq<Query>, q: int, e: int) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < found.len() ==> (#[trigger] found[i]).0@ != (#[trigger] found[j]).0@
    &&& forall|name: Seq<char>| #[trigger] has_entry(found, name) <==> met(queries, q, e, name)
    &&& forall|i: int, kind: Kind|
        0 <= i < found.len() ==> (#[trigger] all_say(queries, q, e, (#[trigger] found[i]).0@, kind)
            <==> found[i].1 == Some(kind))
}

/// Whether one of the first `q` queries, or one of the first `c` columns of the next, has this
/// name.
spec fn listed(queries: Seq<Query>, q: int, c: int, name: Seq<char>) -> bool {
    exists|a: int, b: int|
        0 <= a < queries.len() && 0 <= b < queries[a].columns@.len() && (a < q || (a == q && b < c))
            && (#[trigger] queries[a].columns@[b]).name@ == name
}

} // verus!
/// Whether two columns hold the same, as far as it is known.
#[verus_spec(r => ensures r == (a == b))]
const fn same_kind(a: Option<Kind>, b: Option<Kind>) -> bool {
    matches!(
        (a, b),
        (None, None)
            | (Some(Kind::Number), Some(Kind::Number))
            | (Some(Kind::Text), Some(Kind::Text))
            | (Some(Kind::Bool), Some(Kind::Bool))
            | (Some(Kind::Time), Some(Kind::Time))
            | (Some(Kind::List), Some(Kind::List))
            | (Some(Kind::Mixed), Some(Kind::Mixed))
    )
}

/// Adds the entry at `(q, e)` to what the entries before it agree on.
#[verus_spec(
    requires
        0 <= q < queries@.len(),
        0 <= e < queries@[q as int].kinds@.len(),
        summed(old(found)@, queries@, q as int, e as int),
    ensures
        summed(final(found)@, queries@, q as int, e + 1),
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn agrees(found: &mut Kinds, queries: &[Query], q: usize, e: usize) {
    let name = &queries[q].kinds[e].0;
    let kind = queries[q].kinds[e].1;
    proof_decl! {
        let ghost was = found@;
        let ghost all = queries@;
        let ghost new = name@;
    }
    proof! {
        // What is before the next place is what was, and this entry.
        assert forall|a: int, b: int| #[trigger] before(all, q as int, e + 1, a, b) <==> (before(
            all,
            q as int,
            e as int,
            a,
            b,
        ) || (a == q && b == e)) by {}
        assert(before(all, q as int, e + 1, q as int, e as int));
        assert forall|n: Seq<char>| #[trigger] met(all, q as int, e + 1, n) <==> (met(
            all,
            q as int,
            e as int,
            n,
        ) || n == new) by {
            if met(all, q as int, e as int, n) {
                let (a, b) = choose|a: int, b: int|
                    #[trigger] before(all, q as int, e as int, a, b) && all[a].kinds@[b].0@ == n;
                assert(before(all, q as int, e + 1, a, b));
            }
        }
        assert forall|n: Seq<char>, k: Kind|
            #[trigger] all_say(all, q as int, e + 1, n, k) <==> (all_say(
                all,
                q as int,
                e as int,
                n,
                k,
            ) && (n == new ==> kind == Some(k))) by {
            if all_say(all, q as int, e + 1, n, k) {
                assert forall|a: int, b: int|
                    #[trigger] before(all, q as int, e as int, a, b) && all[a].kinds@[b].0@ == n
                    implies all[a].kinds@[b].1 == Some(k) by {
                    assert(before(all, q as int, e + 1, a, b));
                }
            }
        }
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            found@ == was,
            forall|k: int| 0 <= k < i ==> (#[trigger] was[k]).0@ != new,
            name@ == new,
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        if found[i].0 == *name {
            if !same_kind(found[i].1, kind) {
                found[i].1 = None;
            }
            proof! {
                let now = found@;
                assert(was[i as int].0@ == new);
                assert(now.len() == was.len());
                assert forall|k: int| 0 <= k < now.len() implies (#[trigger] now[k]).0 == was[k].0
                    && (k != i ==> now[k].1 == was[k].1) by {}
                assert forall|n: Seq<char>| #[trigger] has_entry(now, n) <==> met(
                    all,
                    q as int,
                    e + 1,
                    n,
                ) by {
                    assert(has_entry(now, n) == has_entry(was, n)) by {
                        if has_entry(was, n) {
                            let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k]).0@ == n;
                            assert(now[k].0@ == n);
                        }
                        if has_entry(now, n) {
                            let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k]).0@ == n;
                            assert(was[k].0@ == n);
                        }
                    }
                    assert(has_entry(was, new));
                }
                assert forall|j: int, k: Kind| 0 <= j < now.len() implies (#[trigger] all_say(
                    all,
                    q as int,
                    e + 1,
                    (#[trigger] now[j]).0@,
                    k,
                ) <==> now[j].1 == Some(k)) by {
                    assert(now[j].0 == was[j].0);
                    assert(all_say(all, q as int, e as int, was[j].0@, k) <==> was[j].1 == Some(k));
                    if j != i {
                        assert(was[j].0@ != new);
                    }
                }
            }
            return;
        }
        i += 1;
    }
    proof! {
        // No entry before this one has its name, so it says what all of them do.
        assert(!has_entry(was, new));
        assert(!met(all, q as int, e as int, new));
    }
    found.push((name.clone(), kind));
    proof! {
        let now = found@;
        assert(now[was.len() as int].0@ == new);
        assert forall|k: int| 0 <= k < was.len() implies #[trigger] now[k] == was[k] by {}
        assert forall|n: Seq<char>| #[trigger] has_entry(now, n) <==> met(
            all,
            q as int,
            e + 1,
            n,
        ) by {
            if has_entry(was, n) {
                let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k]).0@ == n;
                assert(now[k].0@ == n);
            }
            if has_entry(now, n) && n != new {
                let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k]).0@ == n;
                assert(was[k].0@ == n);
            }
        }
        assert forall|j: int, k: Kind| 0 <= j < now.len() implies (#[trigger] all_say(
            all,
            q as int,
            e + 1,
            (#[trigger] now[j]).0@,
            k,
        ) <==> now[j].1 == Some(k)) by {
            if j < was.len() {
                assert(now[j] == was[j]);
                assert(was[j].0@ != new);
                assert(all_say(all, q as int, e as int, was[j].0@, k) <==> was[j].1 == Some(k));
            } else {
                assert(all_say(all, q as int, e as int, new, k)) by {
                    assert forall|a: int, b: int|
                        #[trigger] before(all, q as int, e as int, a, b) && all[a].kinds@[b].0@
                            == new implies all[a].kinds@[b].1 == Some(k) by {
                        assert(met(all, q as int, e as int, new));
                    }
                }
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < now.len() implies (#[trigger] now[a]).0@ != (
        #[trigger] now[b]).0@ by {
            if b == was.len() {
                assert(was[a].0@ != new);
            }
        }
    }
}

/// What is known of the columns of several queries: what every query that has the
/// column says. Each name of theirs is once, with a kind where every entry of the name
/// says that kind.
#[verus_spec(r =>
    ensures
        forall|i: int, j: int|
            0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0@ != (#[trigger] r@[j]).0@,
        forall|name: Seq<char>| #[trigger] has_entry(r@, name) <==> exists|q: int|
            0 <= q < queries@.len() && has_entry((#[trigger] queries@[q]).kinds@, name),
        forall|i: int, kind: Kind|
            0 <= i < r@.len() ==> ((#[trigger] r@[i]).1 == Some(kind) <==> #[trigger] all_say(
                queries@,
                queries@.len() as int,
                0,
                r@[i].0@,
                kind,
            )),
)]
fn agreed(queries: &[Query]) -> Kinds {
    let mut found: Kinds = Vec::new();
    let mut q = 0;
    proof! {
        assert forall|n: Seq<char>| #[trigger] has_entry(found@, n) <==> met(queries@, 0, 0, n) by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            q <= queries@.len(),
            summed(found@, queries@, q as int, 0),
        decreases queries@.len() - q,
    ))]
    while q < queries.len() {
        let mut e = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                q < queries@.len(),
                e <= queries@[q as int].kinds@.len(),
                summed(found@, queries@, q as int, e as int),
            decreases queries@[q as int].kinds@.len() - e,
        ))]
        while e < queries[q].kinds.len() {
            agrees(&mut found, queries, q, e);
            e += 1;
        }
        proof! {
            let (all, n) = (queries@, queries@[q as int].kinds@.len() as int);
            assert forall|a: int, b: int| #[trigger] before(all, q + 1, 0, a, b) <==> before(
                all,
                q as int,
                n,
                a,
                b,
            ) by {}
            assert forall|name: Seq<char>| #[trigger] met(all, q + 1, 0, name) <==> met(
                all,
                q as int,
                n,
                name,
            ) by {
                if met(all, q + 1, 0, name) {
                    let (a, b) = choose|a: int, b: int|
                        #[trigger] before(all, q + 1, 0, a, b) && all[a].kinds@[b].0@ == name;
                    assert(before(all, q as int, n, a, b));
                }
                if met(all, q as int, n, name) {
                    let (a, b) = choose|a: int, b: int|
                        #[trigger] before(all, q as int, n, a, b) && all[a].kinds@[b].0@ == name;
                    assert(before(all, q + 1, 0, a, b));
                }
            }
            assert forall|name: Seq<char>, k: Kind| #[trigger] all_say(all, q + 1, 0, name, k)
                == all_say(all, q as int, n, name, k) by {
                if all_say(all, q + 1, 0, name, k) {
                    assert forall|a: int, b: int|
                        #[trigger] before(all, q as int, n, a, b) && all[a].kinds@[b].0@ == name
                        implies all[a].kinds@[b].1 == Some(k) by {
                        assert(before(all, q + 1, 0, a, b));
                    }
                }
                if all_say(all, q as int, n, name, k) {
                    assert forall|a: int, b: int|
                        #[trigger] before(all, q + 1, 0, a, b) && all[a].kinds@[b].0@ == name
                        implies all[a].kinds@[b].1 == Some(k) by {
                        assert(before(all, q as int, n, a, b));
                    }
                }
            }
        }
        q += 1;
    }
    proof! {
        assert forall|name: Seq<char>| #[trigger] has_entry(found@, name) <==> exists|a: int|
            0 <= a < queries@.len() && has_entry((#[trigger] queries@[a]).kinds@, name) by {
            let n = queries@.len() as int;
            assert(has_entry(found@, name) <==> met(queries@, n, 0, name));
            if met(queries@, n, 0, name) {
                let (a, b) = choose|a: int, b: int|
                    #[trigger] before(queries@, n, 0, a, b) && queries@[a].kinds@[b].0@ == name;
                assert(has_entry(queries@[a].kinds@, name));
            }
            if exists|a: int|
                0 <= a < queries@.len() && has_entry((#[trigger] queries@[a]).kinds@, name) {
                let a = choose|a: int|
                    0 <= a < queries@.len() && has_entry((#[trigger] queries@[a]).kinds@, name);
                let b = choose|b: int|
                    0 <= b < queries@[a].kinds@.len() && (#[trigger] queries@[a].kinds@[b]).0@
                        == name;
                assert(before(queries@, n, 0, a, b));
            }
        }
    }
    found
}

/// The names of the columns of several queries, each once.
#[verus_spec(r =>
    ensures
        forall|i: int, j: int| 0 <= i < j < r@.len() ==> (#[trigger] r@[i])@ != (#[trigger] r@[j])@,
        forall|name: Seq<char>| #[trigger] is_among(r@, name) <==> exists|q: int|
            0 <= q < queries@.len() && gives_name((#[trigger] queries@[q]).columns@, name),
)]
fn all_columns(queries: &[Query]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut q = 0;
    proof! {
        assert forall|n: Seq<char>| #[trigger] is_among(names@, n) <==> listed(queries@, 0, 0, n) by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            q <= queries@.len(),
            forall|i: int, j: int|
                0 <= i < j < names@.len() ==> (#[trigger] names@[i])@ != (#[trigger] names@[j])@,
            forall|n: Seq<char>| #[trigger] is_among(names@, n) <==> listed(queries@, q as int, 0, n),
        decreases queries@.len() - q,
    ))]
    while q < queries.len() {
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                q < queries@.len(),
                c <= queries@[q as int].columns@.len(),
                forall|i: int, j: int|
                    0 <= i < j < names@.len() ==> (#[trigger] names@[i])@ != (#[trigger] names@[j])@,
                forall|n: Seq<char>| #[trigger] is_among(names@, n)
                    <==> listed(queries@, q as int, c as int, n),
            decreases queries@[q as int].columns@.len() - c,
        ))]
        while c < queries[q].columns.len() {
            let given = &queries[q].columns[c];
            proof_decl! {
                let ghost was = names@;
                let ghost new = given.name@;
            }
            proof! {
                assert forall|n: Seq<char>| #[trigger] listed(queries@, q as int, c + 1, n) <==> (
                listed(queries@, q as int, c as int, n) || n == new) by {
                    if listed(queries@, q as int, c as int, n) {
                        let (a, b) = choose|a: int, b: int|
                            0 <= a < queries@.len() && 0 <= b < queries@[a].columns@.len() && (a < q
                                || (a == q && b < c)) && (#[trigger] queries@[a].columns@[b]).name@
                                == n;
                        assert(queries@[a].columns@[b].name@ == n);
                    }
                    if n == new {
                        assert(queries@[q as int].columns@[c as int].name@ == n);
                    }
                }
            }
            if !has_text(&names, &given.name) {
                names.push(given.name.clone());
                proof! {
                    assert(names@[was.len() as int]@ == new);
                    assert forall|n: Seq<char>| #[trigger] is_among(names@, n) <==> (is_among(was, n)
                        || n == new) by {
                        if is_among(was, n) {
                            let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k])@ == n;
                            assert(names@[k]@ == n);
                        }
                        if is_among(names@, n) && n != new {
                            let k = choose|k: int|
                                0 <= k < names@.len() && (#[trigger] names@[k])@ == n;
                            assert(was[k]@ == n);
                        }
                    }
                }
            }
            c += 1;
        }
        proof! {
            let n = queries@[q as int].columns@.len() as int;
            assert forall|name: Seq<char>| #[trigger] listed(queries@, q + 1, 0, name) == listed(
                queries@,
                q as int,
                n,
                name,
            ) by {
                if listed(queries@, q + 1, 0, name) {
                    let (a, b) = choose|a: int, b: int|
                        0 <= a < queries@.len() && 0 <= b < queries@[a].columns@.len() && (a < q + 1
                            || (a == q + 1 && b < 0)) && (#[trigger] queries@[a].columns@[b]).name@
                            == name;
                    assert(queries@[a].columns@[b].name@ == name);
                }
                if listed(queries@, q as int, n, name) {
                    let (a, b) = choose|a: int, b: int|
                        0 <= a < queries@.len() && 0 <= b < queries@[a].columns@.len() && (a < q || (
                        a == q && b < n)) && (#[trigger] queries@[a].columns@[b]).name@ == name;
                    assert(queries@[a].columns@[b].name@ == name);
                }
            }
        }
        q += 1;
    }
    proof! {
        assert forall|name: Seq<char>| #[trigger] is_among(names@, name) <==> exists|a: int|
            0 <= a < queries@.len() && gives_name((#[trigger] queries@[a]).columns@, name) by {
            let n = queries@.len() as int;
            assert(is_among(names@, name) <==> listed(queries@, n, 0, name));
            if listed(queries@, n, 0, name) {
                let (a, b) = choose|a: int, b: int|
                    0 <= a < queries@.len() && 0 <= b < queries@[a].columns@.len() && (a < n || (a
                        == n && b < 0)) && (#[trigger] queries@[a].columns@[b]).name@ == name;
                assert(gives_name(queries@[a].columns@, name));
            }
            if exists|a: int|
                0 <= a < queries@.len() && gives_name((#[trigger] queries@[a]).columns@, name) {
                let a = choose|a: int|
                    0 <= a < queries@.len() && gives_name((#[trigger] queries@[a]).columns@, name);
                let b = choose|b: int|
                    0 <= b < queries@[a].columns@.len() && (#[trigger] queries@[a].columns@[b]).name@
                        == name;
                assert(queries@[a].columns@[b].name@ == name);
            }
        }
    }
    names
}

/// One query of a `join` or a `union`, and what its commands say of its names.
// unproved(library): it reads a `rowan` tree or the catalogue
fn branch(cx: &Cx, of: &ast::Branch) -> (Cx, Made) {
    let mut inner = cx.inner();
    let stages: Vec<ast::Stage> = of.stages().collect();
    let at = spanned(of.syntax());
    let made = pipeline(&mut inner, of.expr(), &stages, at, MOST_LEVELS);
    (inner, made)
}

/// The query that gives all of these columns by name.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn named_query(inner: &Cx, name: Option<String>, hunt: Hunt, columns: &[String]) -> Query {
    let mut query = Query {
        name,
        hunt,
        columns: Vec::new(),
        kinds: Vec::new(),
    };
    for column in columns {
        query.gives(column, column, inner.scope.kinds.get(column).copied());
    }
    query
}

/// `join (…), (…) on x`.
// unproved(library): it reads a `rowan` tree or the catalogue
pub(super) fn join(
    cx: &mut Cx,
    of: &ast::JoinStage,
    at: ByteSpan,
    columns: &mut Option<Vec<String>>,
) -> Result<Join, Unread> {
    let words: Vec<String> = of
        .syntax()
        .children_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|token| token.kind() == K::JOIN_KIND)
        .map(|token| token.text().to_ascii_lowercase())
        .collect();
    let every = words.iter().any(|word| word == "sql");
    let mut kinds = words.iter().filter(|word| *word != "sql");
    let keeps = match (kinds.next().map(String::as_str), kinds.next()) {
        (None | Some("inner"), None) => Keeps::None,
        (Some("left"), None) => Keeps::Left,
        (Some("outer"), None) => Keeps::Both,
        _ => return Err(unsupported("join")),
    };
    if of.branches().count() > MOST_QUERIES || of.branches().count() < 2 {
        return Err(closed("join"));
    }
    let mut queries = Vec::new();
    for one in of.branches() {
        let (inner, made) = branch(cx, &one);
        // What the other rows' columns clash with is then not known.
        let names = made.columns.ok_or(unsupported("join"))?;
        let name = one.name().map(|name| named(&name));
        queries.push(named_query(&inner, name, made.hunt, &names));
    }
    let on = join_keys(of, &queries).ok_or(unsupported("join"))?;
    key_times(&mut queries, &on);
    if !prefix(&mut queries, &on) {
        return Err(closed("join"));
    }
    let names = all_columns(&queries);
    if names.iter().any(|name| name.starts_with('$')) {
        return Err(unsupported("join"));
    }
    *columns = Some(names);
    cx.scope.new_table(agreed(&queries));
    cx.scope.nulls = true;
    cx.scope.capped = true;
    Ok(Join {
        at,
        keeps,
        every,
        queries: queries.into_iter().map(Query::branch).collect(),
        on,
    })
}

/// The key columns of each query, as `on` names them: `x`, or `a.x = b.y` between two
/// queries. `None` where it is something else.
// unproved(library): it reads a `rowan` tree or the catalogue
fn join_keys(of: &ast::JoinStage, queries: &[Query]) -> Option<Vec<Vec<String>>> {
    let mut keys: Vec<Vec<String>> = vec![Vec::new(); queries.len()];
    let Some(on) = of.on_clause() else {
        return Some(keys);
    };
    for expr in on.exprs().map(strip) {
        match &expr {
            ast::Expr::Field(field) => {
                let name = field_name(field)?;
                for (query, keys) in queries.iter().zip(&mut keys) {
                    if !query.has(&name) {
                        return None;
                    }
                    keys.push(name.clone());
                }
            }
            ast::Expr::Comparison(comparison) => {
                let ([first, second], [left_keys, right_keys]) = (queries, keys.as_mut_slice())
                else {
                    return None;
                };
                if !matches!(comparison.operator()?.kind(), K::EQ | K::EQ_EQ) {
                    return None;
                }
                let ast::Operand::Expr(rhs) = comparison.rhs()? else {
                    return None;
                };
                let (ast::Expr::Field(a), ast::Expr::Field(b)) =
                    (strip(comparison.lhs()?), strip(rhs))
                else {
                    return None;
                };
                let (a, b) = (field_name(&a)?, field_name(&b)?);
                let (left, right) =
                    sides(&a, &b, first, second).or_else(|| sides(&b, &a, first, second))?;
                left_keys.push(left);
                right_keys.push(right);
            }
            _ => return None,
        }
    }
    Some(keys)
}

/// `a` as a column of the first query and `b` of the second, each with or without its
/// query's name before it.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn sides(a: &str, b: &str, first: &Query, second: &Query) -> Option<(String, String)> {
    let column = |name: &str, query: &Query| {
        let bare = query
            .name
            .as_ref()
            .and_then(|own| name.strip_prefix(own.as_str())?.strip_prefix('.'))
            .unwrap_or(name);
        query.has(bare).then(|| bare.to_owned())
    };
    Some((column(a, first)?, column(b, second)?))
}

/// A key that is a time in one query and not in another is the number it is.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn key_times(queries: &mut [Query], keys: &[Vec<String>]) {
    let count = keys.first().map_or(0, Vec::len);
    for place in 0..count {
        let all_times = queries.iter().zip(keys).all(|(query, keys)| {
            keys.get(place)
                .is_none_or(|key| query.kind(key) == Some(Kind::Time))
        });
        if all_times {
            continue;
        }
        for (query, keys) in queries.iter_mut().zip(keys) {
            if let Some(key) = keys.get(place) {
                query.untimed(key);
            }
        }
    }
}

/// Puts the query's name before a column that two queries have and that is no key.
/// `false` where a query that has one has no name.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn prefix(queries: &mut [Query], keys: &[Vec<String>]) -> bool {
    let all: Vec<Vec<String>> = queries
        .iter()
        .map(|query| query.columns.iter().map(|of| of.name.clone()).collect())
        .collect();
    for (index, (query, keys)) in queries.iter_mut().zip(keys).enumerate() {
        let twice = |column: &String| {
            !keys.contains(column)
                && all
                    .iter()
                    .enumerate()
                    .any(|(other, names)| other != index && names.contains(column))
        };
        for given in &mut query.columns {
            if !twice(&given.name) {
                continue;
            }
            let Some(name) = &query.name else {
                return false;
            };
            let new = format!("{name}.{}", given.name);
            for (column, _) in &mut query.kinds {
                if *column == given.name {
                    column.clone_from(&new);
                }
            }
            given.name = new;
        }
    }
    true
}

/// `union (…), (…)`: the rows of every query.
// unproved(library): it reads a `rowan` tree or the catalogue
pub(super) fn union(
    cx: &mut Cx,
    of: &ast::UnionStage,
    columns: &mut Option<Vec<String>>,
) -> Result<Vec<Branch>, Unread> {
    if of.branches().count() > MOST_QUERIES {
        return Err(closed("union"));
    }
    let mut queries = Vec::new();
    for one in of.branches() {
        let (inner, made) = branch(cx, &one);
        let query = match made.columns {
            Some(names) => named_query(&inner, None, made.hunt, &names),
            None if !inner.scope.fresh => of_events(&inner, made.hunt),
            None => return Err(unsupported("union")),
        };
        queries.push(query);
    }
    // A column that only one of them has as a time is a number in all.
    for (name, kind) in agreed(&queries) {
        if kind.is_none() {
            for query in &mut queries {
                query.untimed(&name);
            }
        }
    }
    *columns = Some(all_columns(&queries));
    cx.scope.new_table(agreed(&queries));
    cx.scope.capped = true;
    Ok(queries.into_iter().map(Query::branch).collect())
}

/// The columns a query of a `union` gives of events: what its commands defined, their
/// time and their message.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn of_events(inner: &Cx, hunt: Hunt) -> Query {
    let mut query = named_query(inner, None, hunt, &inner.scope.defined);
    if inner.scope.raw("timestamp") {
        query.gives("$time", "timestamp", Some(Kind::Time));
    }
    if inner.scope.raw("message") {
        query.gives("message", "message", None);
    }
    query
}
