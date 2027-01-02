//! What puts rows together: `join`, `union`, and the tables of `lookup` and
//! `dataset`.

use std::collections::HashSet;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StrSliceExecFns;

use super::context::{Cx, Kind, has_text};
#[cfg(verus_keep_ghost)]
use super::context::{is_among, is_raw};
#[cfg(verus_keep_ghost)]
use super::kinds::agreeing;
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
// unproved(library): it reads a `rowan` tree or the catalogue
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
        (entry.0, Some(Kind::Sure))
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
                self.kinds[i].1 = Some(Kind::Sure);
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

/// The entries of the queries before the entry at `(q, e)`, in the order of the queries and of
/// the entries of each.
spec fn entries_before(queries: Seq<Query>, q: int, e: int) -> Seq<(String, Option<Kind>)>
    decreases q, e,
{
    if e > 0 {
        entries_before(queries, q, e - 1).push(queries[q].kinds@[e - 1])
    } else if q > 0 {
        entries_before(queries, q - 1, queries[q - 1].kinds@.len() as int)
    } else {
        Seq::empty()
    }
}

/// What is known of a column that one side says is `a` and another `b`.
spec fn joined(a: Option<Kind>, b: Option<Kind>) -> Option<Kind> {
    match (a, b) {
        (Some(a), Some(b)) => agreeing(a, b),
        _ => None,
    }
}

/// What the entries of a name say together, each joined to those before it; `None` where
/// none has the name.
spec fn said_of(entries: Seq<(String, Option<Kind>)>, name: Seq<char>) -> Option<Option<Kind>>
    decreases entries.len(),
{
    if entries.len() == 0 {
        None
    } else {
        let before = said_of(entries.drop_last(), name);
        if entries.last().0@ != name {
            before
        } else {
            match before {
                Some(kind) => Some(joined(kind, entries.last().1)),
                None => Some(entries.last().1),
            }
        }
    }
}

/// Whether one of some entries has this name.
spec fn has_entry(kinds: Seq<(String, Option<Kind>)>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < kinds.len() && (#[trigger] kinds[i]).0@ == name
}

/// `found` is what the entries agree on: each of their names once, with what they say.
spec fn summed(found: Seq<(String, Option<Kind>)>, entries: Seq<(String, Option<Kind>)>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < found.len() ==> (#[trigger] found[i]).0@ != (#[trigger] found[j]).0@
    &&& forall|name: Seq<char>| #[trigger]
        has_entry(found, name) <==> said_of(entries, name) is Some
    &&& forall|i: int|
        0 <= i < found.len() ==> said_of(entries, (#[trigger] found[i]).0@) == Some(found[i].1)
}

/// A name is said of exactly where one of the queries has an entry of it.
proof fn lemma_said_of(queries: Seq<Query>, q: int, e: int, name: Seq<char>)
    requires
        0 <= q <= queries.len(),
        0 <= e,
        q < queries.len() ==> e <= queries[q].kinds@.len(),
        q == queries.len() ==> e == 0,
    ensures
        said_of(entries_before(queries, q, e), name) is Some <==> (exists|a: int|
            0 <= a < q && has_entry((#[trigger] queries[a]).kinds@, name)) || (exists|b: int|
            0 <= b < e && (#[trigger] queries[q].kinds@[b]).0@ == name),
    decreases q, e,
{
    if e > 0 {
        lemma_said_of(queries, q, e - 1, name);
        let all = entries_before(queries, q, e);
        assert(all.drop_last() =~= entries_before(queries, q, e - 1));
        assert(all.last() == queries[q].kinds@[e - 1]);
        if exists|b: int| 0 <= b < e && (#[trigger] queries[q].kinds@[b]).0@ == name {
            let b = choose|b: int| 0 <= b < e && (#[trigger] queries[q].kinds@[b]).0@ == name;
            if b < e - 1 {
                assert(queries[q].kinds@[b].0@ == name);
            }
        }
    } else if q > 0 {
        let n = queries[q - 1].kinds@.len() as int;
        lemma_said_of(queries, q - 1, n, name);
        if exists|a: int| 0 <= a < q && has_entry((#[trigger] queries[a]).kinds@, name) {
            let a = choose|a: int| 0 <= a < q && has_entry((#[trigger] queries[a]).kinds@, name);
            if a == q - 1 {
                let b = choose|b: int|
                    0 <= b < queries[a].kinds@.len() && (#[trigger] queries[a].kinds@[b]).0@
                        == name;
                assert(queries[q - 1].kinds@[b].0@ == name);
            }
        }
        if exists|b: int| 0 <= b < n && (#[trigger] queries[q - 1].kinds@[b]).0@ == name {
            assert(has_entry(queries[q - 1].kinds@, name));
        }
    }
}

/// Whether one of the first `q` queries, or one of the first `c` columns of the next, has this
/// name.
spec fn listed(queries: Seq<Query>, q: int, c: int, name: Seq<char>) -> bool {
    exists|a: int, b: int|
        0 <= a < queries.len() && 0 <= b < queries[a].columns@.len() && (a < q || (a == q && b < c))
            && (#[trigger] queries[a].columns@[b]).name@ == name
}

} // verus!
/// What two sides say of a column together.
#[verus_spec(r => ensures r == joined(a, b))]
fn joined_kind(a: Option<Kind>, b: Option<Kind>) -> Option<Kind> {
    match (a, b) {
        (Some(a), Some(b)) => a.agrees(b),
        _ => None,
    }
}

/// Adds the entry at `(q, e)` to what the entries before it agree on.
#[verus_spec(
    requires
        0 <= q < queries@.len(),
        0 <= e < queries@[q as int].kinds@.len(),
        summed(old(found)@, entries_before(queries@, q as int, e as int)),
    ensures
        summed(final(found)@, entries_before(queries@, q as int, e + 1)),
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn agrees(found: &mut Kinds, queries: &[Query], q: usize, e: usize) {
    let name = &queries[q].kinds[e].0;
    let kind = queries[q].kinds[e].1;
    proof_decl! {
        let ghost was = found@;
        let ghost before = entries_before(queries@, q as int, e as int);
        let ghost all = entries_before(queries@, q as int, e + 1);
        let ghost new = name@;
    }
    proof! {
        assert(all.drop_last() =~= before);
        assert(all.last() == queries@[q as int].kinds@[e as int]);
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
            found[i].1 = joined_kind(found[i].1, kind);
            proof! {
                let now = found@;
                assert(was[i as int].0@ == new);
                assert(now.len() == was.len());
                assert forall|k: int| 0 <= k < now.len() implies (#[trigger] now[k]).0 == was[k].0
                    && (k != i ==> now[k].1 == was[k].1) by {}
                assert forall|n: Seq<char>| #[trigger] has_entry(now, n) <==> said_of(all, n)
                    is Some by {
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
                assert forall|j: int| 0 <= j < now.len() implies said_of(
                    all,
                    (#[trigger] now[j]).0@,
                ) == Some(now[j].1) by {
                    assert(now[j].0 == was[j].0);
                    assert(said_of(before, was[j].0@) == Some(was[j].1));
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
        // No entry before this one has its name, so it says what is said of it.
        assert(!has_entry(was, new));
        assert(said_of(before, new) is None);
    }
    found.push((name.clone(), kind));
    proof! {
        let now = found@;
        assert(now[was.len() as int].0@ == new);
        assert forall|k: int| 0 <= k < was.len() implies #[trigger] now[k] == was[k] by {}
        assert forall|n: Seq<char>| #[trigger] has_entry(now, n) <==> said_of(all, n) is Some by {
            if has_entry(was, n) {
                let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k]).0@ == n;
                assert(now[k].0@ == n);
            }
            if has_entry(now, n) && n != new {
                let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k]).0@ == n;
                assert(was[k].0@ == n);
            }
        }
        assert forall|j: int| 0 <= j < now.len() implies said_of(all, (#[trigger] now[j]).0@)
            == Some(now[j].1) by {
            if j < was.len() {
                assert(now[j] == was[j]);
                assert(was[j].0@ != new);
                assert(said_of(before, was[j].0@) == Some(was[j].1));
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
/// column says. Each name of theirs is once, with what its entries say together, one joined
/// to those before it (`said_of`): the kind that all of them say, a number where some say
/// that it is never `NaN` and the others do not, and else nothing.
#[verus_spec(r =>
    ensures
        forall|i: int, j: int|
            0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0@ != (#[trigger] r@[j]).0@,
        forall|name: Seq<char>| #[trigger] has_entry(r@, name) <==> exists|q: int|
            0 <= q < queries@.len() && has_entry((#[trigger] queries@[q]).kinds@, name),
        forall|i: int|
            0 <= i < r@.len() ==> said_of(
                entries_before(queries@, queries@.len() as int, 0),
                (#[trigger] r@[i]).0@,
            ) == Some(r@[i].1),
)]
fn agreed(queries: &[Query]) -> Kinds {
    let mut found: Kinds = Vec::new();
    let mut q = 0;
    proof! {
        assert forall|n: Seq<char>| #[trigger] has_entry(found@, n) <==> said_of(
            entries_before(queries@, 0, 0),
            n,
        ) is Some by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            q <= queries@.len(),
            summed(found@, entries_before(queries@, q as int, 0)),
        decreases queries@.len() - q,
    ))]
    while q < queries.len() {
        let mut e = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                q < queries@.len(),
                e <= queries@[q as int].kinds@.len(),
                summed(found@, entries_before(queries@, q as int, e as int)),
            decreases queries@[q as int].kinds@.len() - e,
        ))]
        while e < queries[q].kinds.len() {
            agrees(&mut found, queries, q, e);
            e += 1;
        }
        proof! {
            assert(entries_before(queries@, q + 1, 0) == entries_before(
                queries@,
                q as int,
                queries@[q as int].kinds@.len() as int,
            ));
        }
        q += 1;
    }
    proof! {
        assert forall|name: Seq<char>| #[trigger] has_entry(found@, name) <==> exists|a: int|
            0 <= a < queries@.len() && has_entry((#[trigger] queries@[a]).kinds@, name) by {
            lemma_said_of(queries@, queries@.len() as int, 0, name);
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
#[expect(clippy::too_many_lines, reason = "most of them are its proof")]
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
fn branch(cx: &mut Cx, of: &ast::Branch) -> (Cx, Made) {
    let mut inner = cx.inner();
    let stages: Vec<ast::Stage> = of.stages().collect();
    let at = spanned(of.syntax());
    let made = pipeline(&mut inner, of.expr(), &stages, at, MOST_LEVELS);
    cx.scope.stored.extend(inner.scope.stored.iter().cloned());
    (inner, made)
}

verus! {

/// Whether the column at a place of a query is this one, not counted, with this kind.
spec fn gives_at(
    query: Query,
    at: int,
    from: Seq<char>,
    name: Seq<char>,
    kind: Option<Kind>,
) -> bool {
    &&& query.columns@[at].from@ == from
    &&& query.columns@[at].name@ == name
    &&& !query.columns@[at].counted
    &&& query.kinds@[at].0@ == name
    &&& query.kinds@[at].1 == kind
}

} // verus!
/// The query that gives all of these columns by name.
#[verus_spec(r =>
    ensures
        r.name == name,
        r.hunt == hunt,
        r.columns@.len() == columns@.len(),
        r.kinds@.len() == columns@.len(),
        forall|i: int|
            0 <= i < columns@.len() ==> gives_at(
                r,
                i,
                (#[trigger] columns@[i])@,
                columns@[i]@,
                inner.scope.kinds.at(columns@[i]@),
            ),
)]
fn named_query(inner: &Cx, name: Option<String>, hunt: Hunt, columns: &[String]) -> Query {
    let mut query = Query {
        name,
        hunt,
        columns: Vec::new(),
        kinds: Vec::new(),
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            query.name == name,
            query.hunt == hunt,
            query.columns@.len() == i,
            query.kinds@.len() == i,
            forall|k: int|
                0 <= k < i ==> gives_at(
                    query,
                    k,
                    (#[trigger] columns@[k])@,
                    columns@[k]@,
                    inner.scope.kinds.at(columns@[k]@),
                ),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let column = columns[i].as_str();
        let kind = inner.scope.kinds.get(column).copied();
        proof_decl! { let ghost was = query; }
        query.gives(column, column, kind);
        proof! {
            assert forall|k: int| 0 <= k < i implies query.columns@[k] == was.columns@[k]
                && #[trigger] query.kinds@[k] == was.kinds@[k] by {
                assert(query.columns@.drop_last()[k] == was.columns@[k]);
                assert(query.kinds@.drop_last()[k] == was.kinds@[k]);
            }
        }
        i += 1;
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
    if links_twice(&on) {
        return Err(closed("join"));
    }
    key_times(&mut queries, &on);
    if !prefix(&mut queries, &on) || shares_a_name(&queries, &on) {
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
    // "If not set, each row in the first query joins with the first row in the remaining queries",
    // whatever the kind of the join.
    let every = words.iter().any(|word| word == "sql") && on.iter().any(|keys| !keys.is_empty());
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

verus! {

/// A name without its query's own name and a `.` before it, where it has them.
spec fn without(name: Seq<char>, own: Option<String>) -> Seq<char> {
    match own {
        Some(own) if own@.push('.').is_prefix_of(name) => name.skip(own@.len() + 1int),
        _ => name,
    }
}

} // verus!
/// `name` without `own.` before it.
#[verus_spec(r => ensures r@ == without(name@, query.name))]
fn unprefixed<'a>(name: &'a str, query: &Query) -> &'a str {
    if let Some(own) = &query.name {
        let (len, n) = (name.unicode_len(), own.as_str().unicode_len());
        let starts =
            n < len && name.substring_char(0, n) == own.as_str() && name.get_char(n) == '.';
        proof! {
            let with = own@.push('.');
            if starts {
                assert(name@.subrange(0, with.len() as int) =~= with);
                assert(name@.subrange(n + 1, len as int) =~= name@.skip(n + 1));
            }
            if with.is_prefix_of(name@) {
                assert(name@.subrange(0, n as int) =~= with.subrange(0, n as int));
                assert(with.subrange(0, n as int) =~= own@);
                assert(name@.subrange(0, with.len() as int)[n as int] == with[n as int]);
            }
        }
        if starts {
            return name.substring_char(n + 1, len);
        }
    }
    name
}

/// `a` as a column of the first query and `b` of the second, each with or without its
/// query's name before it. A name that has its query's name before it is read without
/// it, and only so: where the query has no column of what is left, it is not then read
/// as it is written.
#[verus_spec(r =>
    ensures
        r is Some <==> gives_name(first.columns@, without(a@, first.name))
            && gives_name(second.columns@, without(b@, second.name)),
        r matches Some(found) ==> found.0@ == without(a@, first.name)
            && found.1@ == without(b@, second.name),
)]
fn sides(a: &str, b: &str, first: &Query, second: &Query) -> Option<(String, String)> {
    let a = unprefixed(a, first);
    if !first.has(a) {
        return None;
    }
    let b = unprefixed(b, second);
    if !second.has(b) {
        return None;
    }
    Some((a.to_owned(), b.to_owned()))
}

verus! {

/// The key at a place, by its characters, where there is one.
spec fn key_at(keys: Seq<String>, place: int) -> Option<Seq<char>> {
    if 0 <= place < keys.len() {
        Some(keys[place]@)
    } else {
        None
    }
}

/// Whether the keys of a query at two places are one.
spec fn same_keys(keys: Seq<Vec<String>>, query: int, a: int, b: int) -> bool {
    key_at(keys[query]@, a) == key_at(keys[query]@, b)
}

/// Whether the keys of some query are one at two places, and those of the first query are not,
/// or the other way round.
spec fn linked_twice(keys: Seq<Vec<String>>) -> bool {
    exists|earlier: int, later: int, query: int|
        0 <= earlier < later < places(keys) && 0 <= query < keys.len() && #[trigger] same_keys(
            keys,
            query,
            earlier,
            later,
        ) != same_keys(keys, 0, earlier, later)
}

/// Whether a column of a query is no key of another's and has the name of another column.
spec fn name_shared(
    queries: Seq<Query>,
    keys: Seq<Vec<String>>,
    index: int,
    place: int,
    other: int,
    at: int,
) -> bool {
    let name = queries[index].columns@[place].name@;
    &&& !(other == index && at == place)
    &&& !(other != index && is_among(keys[index]@, name))
    &&& queries[other].columns@[at].name@ == name
}

/// Whether one of the columns of a query that has keys is.
spec fn some_name_shared(queries: Seq<Query>, keys: Seq<Vec<String>>) -> bool {
    exists|index: int, place: int, other: int, at: int|
        0 <= index < queries.len() && index < keys.len() && 0 <= place
            < queries[index].columns@.len() && 0 <= other < queries.len() && 0 <= at
            < queries[other].columns@.len() && #[trigger] name_shared(
            queries,
            keys,
            index,
            place,
            other,
            at,
        )
}

} // verus!
/// Whether the keys at two places are one.
#[verus_spec(r => ensures r == (key_at(keys@, a as int) == key_at(keys@, b as int)))]
fn is_same_key(keys: &[String], a: usize, b: usize) -> bool {
    if a < keys.len() && b < keys.len() {
        keys[a] == keys[b]
    } else {
        a >= keys.len() && b >= keys.len()
    }
}

/// Whether two columns of one query are keys for the same column of another: "You cannot link two
/// fields of the same query" (the reference), as `a.x = b.y, b.y = a.z` does.
#[verus_spec(r => ensures r == linked_twice(keys@))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn links_twice(keys: &[Vec<String>]) -> bool {
    let count = if keys.is_empty() { 0 } else { keys[0].len() };
    let mut later = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            later <= count,
            count == places(keys@),
            forall|a: int, b: int, q: int|
                0 <= a < b < later && 0 <= q < keys@.len() ==> #[trigger] same_keys(keys@, q, a, b)
                    == same_keys(keys@, 0, a, b),
        decreases count - later,
    ))]
    while later < count {
        let mut earlier = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                earlier <= later < count,
                forall|a: int, q: int|
                    0 <= a < earlier && 0 <= q < keys@.len() ==> #[trigger] same_keys(
                        keys@,
                        q,
                        a,
                        later as int,
                    ) == same_keys(keys@, 0, a, later as int),
            decreases later - earlier,
        ))]
        while earlier < later {
            let first = is_same_key(&keys[0], earlier, later);
            let mut query = 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    1 <= query <= keys@.len(),
                    earlier < later < count,
                    first == same_keys(keys@, 0, earlier as int, later as int),
                    forall|q: int|
                        0 <= q < query ==> #[trigger] same_keys(
                            keys@,
                            q,
                            earlier as int,
                            later as int,
                        ) == first,
                decreases keys@.len() - query,
            ))]
            while query < keys.len() {
                if is_same_key(&keys[query], earlier, later) != first {
                    proof! {
                        assert(same_keys(keys@, query as int, earlier as int, later as int)
                            != same_keys(keys@, 0, earlier as int, later as int));
                    }
                    return true;
                }
                query += 1;
            }
            earlier += 1;
        }
        later += 1;
    }
    false
}

/// Whether a column that is no key has the name of another once [`prefix`] has named them: a query
/// `a` with the columns `x` and `a.x`. SentinelOne refuses a name of a query that is one of a field.
#[verus_spec(r => ensures r == some_name_shared(queries@, keys@))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(clippy::too_many_lines, reason = "most of them are its proof")]
fn shares_a_name(queries: &[Query], keys: &[Vec<String>]) -> bool {
    let mut index = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            index <= queries@.len(),
            index <= keys@.len(),
            forall|i: int, p: int, o: int, a: int|
                0 <= i < index && 0 <= p < queries@[i].columns@.len() && 0 <= o < queries@.len()
                    && 0 <= a < queries@[o].columns@.len() ==> !#[trigger] name_shared(
                    queries@,
                    keys@,
                    i,
                    p,
                    o,
                    a,
                ),
        decreases queries@.len() - index,
    ))]
    while index < queries.len() && index < keys.len() {
        let mut place = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index < queries@.len(),
                index < keys@.len(),
                place <= queries@[index as int].columns@.len(),
                forall|p: int, o: int, a: int|
                    0 <= p < place && 0 <= o < queries@.len() && 0 <= a
                        < queries@[o].columns@.len() ==> !#[trigger] name_shared(
                        queries@,
                        keys@,
                        index as int,
                        p,
                        o,
                        a,
                    ),
            decreases queries@[index as int].columns@.len() - place,
        ))]
        while place < queries[index].columns.len() {
            let name = queries[index].columns[place].name.as_str();
            let is_key = has_text(&keys[index], name);
            let mut other = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    index < queries@.len(),
                    index < keys@.len(),
                    place < queries@[index as int].columns@.len(),
                    name@ == queries@[index as int].columns@[place as int].name@,
                    is_key == is_among(keys@[index as int]@, name@),
                    other <= queries@.len(),
                    forall|o: int, a: int|
                        0 <= o < other && 0 <= a < queries@[o].columns@.len()
                            ==> !#[trigger] name_shared(
                            queries@,
                            keys@,
                            index as int,
                            place as int,
                            o,
                            a,
                        ),
                decreases queries@.len() - other,
            ))]
            while other < queries.len() {
                let mut at = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        index < queries@.len(),
                        index < keys@.len(),
                        place < queries@[index as int].columns@.len(),
                        name@ == queries@[index as int].columns@[place as int].name@,
                        is_key == is_among(keys@[index as int]@, name@),
                        other < queries@.len(),
                        at <= queries@[other as int].columns@.len(),
                        forall|a: int|
                            0 <= a < at ==> !#[trigger] name_shared(
                                queries@,
                                keys@,
                                index as int,
                                place as int,
                                other as int,
                                a,
                            ),
                    decreases queries@[other as int].columns@.len() - at,
                ))]
                while at < queries[other].columns.len() {
                    let itself = other == index && at == place;
                    let keyed = other != index && is_key;
                    if !itself && !keyed && queries[other].columns[at].name.as_str() == name {
                        proof! {
                            assert(name_shared(
                                queries@,
                                keys@,
                                index as int,
                                place as int,
                                other as int,
                                at as int,
                            ));
                        }
                        return true;
                    }
                    at += 1;
                }
                other += 1;
            }
            place += 1;
        }
        index += 1;
    }
    false
}

verus! {

/// What a query has that the keys of a join change: its columns, and what they hold.
#[cfg(verus_keep_ghost)]
type Told = (Seq<Given>, Seq<(String, Option<Kind>)>);

spec fn told(query: Query) -> Told {
    (query.columns@, query.kinds@)
}

/// Whether every query that has a key at this place has a time there.
spec fn all_times(of: Seq<Told>, keys: Seq<Vec<String>>, place: int) -> bool {
    forall|i: int|
        0 <= i < of.len() && i < keys.len() && place < (#[trigger] keys[i])@.len() ==> first_kind(
            (#[trigger] of[i]).1,
            keys[i]@[place]@,
        ) == Some(Kind::Time)
}

/// A query with its key at this place untimed.
spec fn key_untimed(of: Told, keys: Seq<Vec<String>>, i: int, place: int) -> Told {
    if i < keys.len() && place < keys[i]@.len() {
        let key = keys[i]@[place]@;
        (untimed_columns(of.0, key, timed(of.1, key)), untimed_kinds(of.1, key))
    } else {
        of
    }
}

/// What the queries are after one place of the keys: as they were where every query has a
/// time there, else each with its key untimed.
spec fn place_told(of: Seq<Told>, keys: Seq<Vec<String>>, place: int) -> Seq<Told> {
    if all_times(of, keys, place) {
        of
    } else {
        Seq::new(of.len(), |i: int| key_untimed(of[i], keys, i, place))
    }
}

/// What the queries are after the first `n` places, each read of what those before it left.
spec fn places_told(of: Seq<Told>, keys: Seq<Vec<String>>, n: int) -> Seq<Told>
    decreases n,
{
    if n <= 0 {
        of
    } else {
        place_told(places_told(of, keys, n - 1), keys, n - 1)
    }
}

/// How many places the keys have.
spec fn places(keys: Seq<Vec<String>>) -> int {
    if keys.len() == 0 {
        0
    } else {
        keys[0]@.len() as int
    }
}

} // verus!
/// Whether every query that has a key at this place has a time there.
#[verus_spec(r =>
    ensures
        r == all_times(queries@.map_values(|query: Query| told(query)), keys@, place as int),
)]
fn times_at(queries: &[Query], keys: &[Vec<String>], place: usize) -> bool {
    proof_decl! { let ghost of = queries@.map_values(|query: Query| told(query)); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= queries@.len(),
            i <= keys@.len(),
            of == queries@.map_values(|query: Query| told(query)),
            forall|k: int|
                0 <= k < i && place < (#[trigger] keys@[k])@.len() ==> first_kind(
                    (#[trigger] of[k]).1,
                    keys@[k]@[place as int]@,
                ) == Some(Kind::Time),
        decreases queries@.len() - i,
    ))]
    while i < queries.len() && i < keys.len() {
        proof! { assert(of[i as int] == told(queries@[i as int])); }
        if place < keys[i].len()
            && !matches!(queries[i].kind(keys[i][place].as_str()), Some(Kind::Time))
        {
            return false;
        }
        i += 1;
    }
    true
}

/// A key that is a time in one query and not in another is the number it is. The places
/// are taken in turn.
#[verus_spec(
    ensures
        final(queries)@.len() == old(queries)@.len(),
        final(queries)@.map_values(|query: Query| told(query)) == places_told(
            old(queries)@.map_values(|query: Query| told(query)),
            keys@,
            places(keys@),
        ),
        forall|i: int|
            0 <= i < old(queries)@.len() ==> (#[trigger] final(queries)@[i]).name == old(
                queries,
            )@[i].name && final(queries)@[i].hunt == old(queries)@[i].hunt,
)]
fn key_times(queries: &mut [Query], keys: &[Vec<String>]) {
    proof_decl! { let ghost of = queries@.map_values(|query: Query| told(query)); }
    let count = if keys.is_empty() { 0 } else { keys[0].len() };
    let mut place = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            place <= count,
            count == places(keys@),
            queries@.len() == old(queries)@.len(),
            queries@.map_values(|query: Query| told(query))
                == places_told(of, keys@, place as int),
            forall|i: int|
                0 <= i < queries@.len() ==> (#[trigger] queries@[i]).name == old(queries)@[i].name
                    && queries@[i].hunt == old(queries)@[i].hunt,
        decreases count - place,
    ))]
    while place < count {
        proof_decl! { let ghost was = queries@.map_values(|query: Query| told(query)); }
        if !times_at(queries, keys, place) {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= queries@.len(),
                    i <= keys@.len(),
                    queries@.len() == old(queries)@.len(),
                    was.len() == queries@.len(),
                    forall|k: int|
                        0 <= k < i ==> told(#[trigger] queries@[k])
                            == key_untimed(was[k], keys@, k, place as int),
                    forall|k: int| i <= k < queries@.len() ==> told(#[trigger] queries@[k]) == was[k],
                    forall|k: int|
                        0 <= k < queries@.len() ==> (#[trigger] queries@[k]).name
                            == old(queries)@[k].name && queries@[k].hunt == old(queries)@[k].hunt,
                decreases queries@.len() - i,
            ))]
            while i < queries.len() && i < keys.len() {
                if place < keys[i].len() {
                    queries[i].untimed(keys[i][place].as_str());
                }
                i += 1;
            }
        }
        proof! {
            assert(queries@.map_values(|query: Query| told(query)) =~= place_told(
                was,
                keys@,
                place as int,
            ));
        }
        place += 1;
    }
}

verus! {

/// Whether a column is no key, and another of the queries has one of its name too.
spec fn twice(all: Seq<Vec<String>>, keys: Seq<String>, index: int, column: Seq<char>) -> bool {
    &&& !is_among(keys, column)
    &&& exists|other: int|
        0 <= other < all.len() && other != index && is_among((#[trigger] all[other])@, column)
}

/// The same, asked of the queries.
spec fn shared(queries: Seq<Query>, keys: Seq<String>, index: int, column: Seq<char>) -> bool {
    &&& !is_among(keys, column)
    &&& exists|other: int|
        0 <= other < queries.len() && other != index && gives_name(
            (#[trigger] queries[other]).columns@,
            column,
        )
}

/// A name with its query's name and a `.` before it.
spec fn dotted(own: Seq<char>, name: Seq<char>) -> Seq<char> {
    own.push('.') + name
}

/// What some entries say, by the characters of their names.
spec fn said(kinds: Seq<(String, Option<Kind>)>) -> Seq<(Seq<char>, Option<Kind>)> {
    kinds.map_values(|entry: (String, Option<Kind>)| (entry.0@, entry.1))
}

/// The entries with each of one name under another.
spec fn renamed(said: Seq<(Seq<char>, Option<Kind>)>, from: Seq<char>, to: Seq<char>) -> Seq<
    (Seq<char>, Option<Kind>),
> {
    said.map_values(
        |entry: (Seq<char>, Option<Kind>)|
            if entry.0 == from {
                (to, entry.1)
            } else {
                entry
            },
    )
}

/// What a query's entries say after its first `n` columns: where another query has the
/// column's name too, the entries that have that name by then are renamed with it.
spec fn kinds_after(
    query: Query,
    all: Seq<Vec<String>>,
    keys: Seq<String>,
    index: int,
    n: int,
) -> Seq<(Seq<char>, Option<Kind>)>
    decreases n,
{
    if n <= 0 {
        said(query.kinds@)
    } else {
        let before = kinds_after(query, all, keys, index, n - 1);
        let column = query.columns@[n - 1].name@;
        if twice(all, keys, index, column) {
            renamed(before, column, dotted(query.name->0@, column))
        } else {
            before
        }
    }
}

/// Whether `after` is `query` with its name before each column that another has too.
spec fn prefixed(
    query: Query,
    after: Query,
    all: Seq<Vec<String>>,
    keys: Seq<String>,
    index: int,
) -> bool {
    &&& after.name == query.name
    &&& after.hunt == query.hunt
    &&& after.columns@.len() == query.columns@.len()
    &&& forall|c: int|
        0 <= c < query.columns@.len() ==> {
            let (old, new) = (query.columns@[c], #[trigger] after.columns@[c]);
            &&& new.from == old.from
            &&& new.counted == old.counted
            &&& new.name@ == if twice(all, keys, index, old.name@) {
                dotted(query.name->0@, old.name@)
            } else {
                old.name@
            }
        }
    &&& said(after.kinds@) == kinds_after(query, all, keys, index, query.columns@.len() as int)
}

/// Whether a query with no name has a column that another has too.
spec fn nameless(query: Query, all: Seq<Vec<String>>, keys: Seq<String>, index: int) -> bool {
    &&& query.name is None
    &&& exists|c: int|
        0 <= c < query.columns@.len() && twice(
            all,
            keys,
            index,
            (#[trigger] query.columns@[c]).name@,
        )
}

/// `all` holds the names of the queries' columns.
spec fn names_held(all: Seq<Vec<String>>, queries: Seq<Query>) -> bool {
    &&& all.len() == queries.len()
    &&& forall|a: int|
        0 <= a < all.len() ==> (#[trigger] all[a])@.len() == queries[a].columns@.len()
    &&& forall|a: int, b: int|
        0 <= a < all.len() && 0 <= b < queries[a].columns@.len() ==> (#[trigger] all[a]@[b])@
            == queries[a].columns@[b].name@
}

/// So a column is twice in the names where it is shared between the queries.
proof fn lemma_shared(
    all: Seq<Vec<String>>,
    queries: Seq<Query>,
    keys: Seq<String>,
    index: int,
    column: Seq<char>,
)
    requires
        names_held(all, queries),
    ensures
        twice(all, keys, index, column) == shared(queries, keys, index, column),
{
    assert forall|a: int| 0 <= a < all.len() implies is_among((#[trigger] all[a])@, column)
        == gives_name(queries[a].columns@, column) by {
        if is_among(all[a]@, column) {
            let b = choose|b: int| 0 <= b < all[a]@.len() && (#[trigger] all[a]@[b])@ == column;
            assert(queries[a].columns@[b].name@ == column);
        }
        if gives_name(queries[a].columns@, column) {
            let b = choose|b: int|
                0 <= b < queries[a].columns@.len() && (#[trigger] queries[a].columns@[b]).name@
                    == column;
            assert(all[a]@[b]@ == column);
        }
    }
    if twice(all, keys, index, column) {
        let a = choose|a: int|
            0 <= a < all.len() && a != index && is_among((#[trigger] all[a])@, column);
        assert(gives_name(queries[a].columns@, column));
    }
    if shared(queries, keys, index, column) {
        let a = choose|a: int|
            0 <= a < queries.len() && a != index && gives_name(
                (#[trigger] queries[a]).columns@,
                column,
            );
        assert(is_among(all[a]@, column));
    }
}

} // verus!
/// The names of each query's columns.
#[verus_spec(r => ensures names_held(r@, queries@))]
fn column_names(queries: &[Query]) -> Vec<Vec<String>> {
    let mut all: Vec<Vec<String>> = Vec::new();
    let mut q = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            q <= queries@.len(),
            names_held(all@, queries@.take(q as int)),
        decreases queries@.len() - q,
    ))]
    while q < queries.len() {
        let mut names: Vec<String> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                q < queries@.len(),
                c <= queries@[q as int].columns@.len(),
                names@.len() == c,
                forall|b: int|
                    0 <= b < c ==> (#[trigger] names@[b])@ == queries@[q as int].columns@[b].name@,
            decreases queries@[q as int].columns@.len() - c,
        ))]
        while c < queries[q].columns.len() {
            names.push(queries[q].columns[c].name.clone());
            c += 1;
        }
        all.push(names);
        q += 1;
    }
    proof! { assert(queries@.take(q as int) =~= queries@); }
    all
}

/// Whether a column is no key, and another query has one of its name too.
#[verus_spec(r => ensures r == twice(all@, keys@, index as int, column@))]
fn is_twice(all: &[Vec<String>], keys: &[String], index: usize, column: &str) -> bool {
    if has_text(keys, column) {
        return false;
    }
    let mut other = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            other <= all@.len(),
            !is_among(keys@, column@),
            forall|k: int|
                0 <= k < other && k != index ==> !is_among((#[trigger] all@[k])@, column@),
        decreases all@.len() - other,
    ))]
    while other < all.len() {
        if other != index && has_text(&all[other], column) {
            return true;
        }
        other += 1;
    }
    false
}

/// Puts a query's name before each of its columns that another has too. `false` where it
/// has such a column and no name.
#[verus_spec(r =>
    ensures
        r == !nameless(*old(query), all@, keys@, index as int),
        r ==> prefixed(*old(query), *final(query), all@, keys@, index as int),
)]
fn prefix_one(query: &mut Query, all: &[Vec<String>], keys: &[String], index: usize) -> bool {
    let mut c = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= old(query).columns@.len(),
            query.name == old(query).name,
            query.hunt == old(query).hunt,
            query.columns@.len() == old(query).columns@.len(),
            query.name is None ==> forall|k: int|
                0 <= k < c ==> !twice(
                    all@,
                    keys@,
                    index as int,
                    (#[trigger] old(query).columns@[k]).name@,
                ),
            forall|k: int|
                c <= k < old(query).columns@.len() ==> #[trigger] query.columns@[k]
                    == old(query).columns@[k],
            forall|k: int|
                0 <= k < c ==> {
                    let (was, new) = (old(query).columns@[k], #[trigger] query.columns@[k]);
                    &&& new.from == was.from
                    &&& new.counted == was.counted
                    &&& new.name@ == if twice(all@, keys@, index as int, was.name@) {
                        dotted(old(query).name->0@, was.name@)
                    } else {
                        was.name@
                    }
                },
            said(query.kinds@) == kinds_after(*old(query), all@, keys@, index as int, c as int),
        decreases old(query).columns@.len() - c,
    ))]
    while c < query.columns.len() {
        if is_twice(all, keys, index, query.columns[c].name.as_str()) {
            let Some(name) = &query.name else {
                proof! { assert(old(query).columns@[c as int] == query.columns@[c as int]); }
                return false;
            };
            let mut new = name.clone();
            new.push('.');
            new.push_str(query.columns[c].name.as_str());
            proof_decl! {
                let ghost was = query.kinds@;
                let ghost from = query.columns@[c as int].name@;
                let ghost to = new@;
            }
            proof! {
                assert(to =~= dotted(old(query).name->0@, from));
            }
            proof_decl! { let ghost before_columns = query.columns@; }
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= was.len(),
                    c < query.columns@.len(),
                    query.columns@[c as int].name@ == from,
                    new@ == to,
                    query.name == old(query).name,
                    query.hunt == old(query).hunt,
                    query.columns@ == before_columns,
                    query.kinds@.len() == was.len(),
                    forall|j: int|
                        0 <= j < k ==> said(query.kinds@)[j]
                            == #[trigger] renamed(said(was), from, to)[j],
                    forall|j: int| k <= j < was.len() ==> #[trigger] query.kinds@[j] == was[j],
                decreases was.len() - k,
            ))]
            while k < query.kinds.len() {
                if query.kinds[k].0 == query.columns[c].name {
                    query.kinds[k] = (new.clone(), query.kinds[k].1);
                }
                k += 1;
            }
            query.columns[c].name = new;
            proof! { assert(said(query.kinds@) =~= renamed(said(was), from, to)); }
        }
        c += 1;
    }
    true
}

/// Puts the query's name before a column that two queries have and that is no key.
/// `false` where a query that has one has no name. The entries of `kinds` are renamed
/// with their columns, one column after another (`kinds_after`): a name that a column
/// has got is renamed again with a later column that was written so.
#[verus_spec(r =>
    ensures
        final(queries)@.len() == old(queries)@.len(),
        r <==> forall|i: int, c: int|
            0 <= i < old(queries)@.len() && i < keys@.len() && old(queries)@[i].name is None && 0
                <= c < old(queries)@[i].columns@.len() ==> !#[trigger] shared(
                old(queries)@,
                keys@[i]@,
                i,
                old(queries)@[i].columns@[c].name@,
            ),
        r ==> exists|all: Seq<Vec<String>>| #[trigger] names_held(all, old(queries)@) && (forall|i: int|
            0 <= i < old(queries)@.len() && i < keys@.len() ==> prefixed(
                old(queries)@[i],
                #[trigger] final(queries)@[i],
                all,
                keys@[i]@,
                i,
            )),
        r ==> forall|i: int|
            keys@.len() <= i < old(queries)@.len() ==> #[trigger] final(queries)@[i] == old(
                queries,
            )@[i],
)]
fn prefix(queries: &mut [Query], keys: &[Vec<String>]) -> bool {
    let all = column_names(queries);
    let mut index = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            index <= queries@.len(),
            index <= keys@.len(),
            queries@.len() == old(queries)@.len(),
            names_held(all@, old(queries)@),
            forall|i: int|
                0 <= i < index ==> !nameless(#[trigger] old(queries)@[i], all@, keys@[i]@, i),
            forall|i: int|
                0 <= i < index ==> prefixed(
                    old(queries)@[i],
                    #[trigger] queries@[i],
                    all@,
                    keys@[i]@,
                    i,
                ),
            forall|i: int|
                index <= i < queries@.len() ==> #[trigger] queries@[i] == old(queries)@[i],
        decreases queries@.len() - index,
    ))]
    while index < queries.len() && index < keys.len() {
        if !prefix_one(&mut queries[index], &all, &keys[index], index) {
            proof! {
                let i = index as int;
                let query = old(queries)@[i];
                let c = choose|c: int|
                    0 <= c < query.columns@.len() && twice(
                        all@,
                        keys@[i]@,
                        i,
                        (#[trigger] query.columns@[c]).name@,
                    );
                lemma_shared(all@, old(queries)@, keys@[i]@, i, query.columns@[c].name@);
                assert(shared(old(queries)@, keys@[i]@, i, old(queries)@[i].columns@[c].name@));
            }
            return false;
        }
        index += 1;
    }
    proof! {
        assert forall|i: int, c: int|
            0 <= i < old(queries)@.len() && i < keys@.len() && old(queries)@[i].name is None && 0
                <= c < old(queries)@[i].columns@.len() implies !#[trigger] shared(
            old(queries)@,
            keys@[i]@,
            i,
            old(queries)@[i].columns@[c].name@,
        ) by {
            let query = old(queries)@[i];
            assert(!nameless(query, all@, keys@[i]@, i));
            lemma_shared(all@, old(queries)@, keys@[i]@, i, query.columns@[c].name@);
        }
        assert(names_held(all@, old(queries)@));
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
/// time and their message, each of the two where its name is still the event's own.
#[verus_spec(r =>
    ensures
        ({
            let defined = inner.scope.defined@;
            let time: int = if is_raw(inner.scope, "timestamp"@) { 1 } else { 0 };
            let message: int = if is_raw(inner.scope, "message"@) { 1 } else { 0 };
            &&& r.name is None
            &&& r.hunt == hunt
            &&& r.columns@.len() == defined.len() + time + message
            &&& r.kinds@.len() == r.columns@.len()
            &&& forall|i: int|
                0 <= i < defined.len() ==> gives_at(
                    r,
                    i,
                    (#[trigger] defined[i])@,
                    defined[i]@,
                    inner.scope.kinds.at(defined[i]@),
                )
            &&& time == 1 ==> gives_at(
                r,
                defined.len() as int,
                "$time"@,
                "timestamp"@,
                Some(Kind::Time),
            )
            &&& message == 1 ==> gives_at(r, defined.len() + time, "message"@, "message"@, None)
        }),
)]
fn of_events(inner: &Cx, hunt: Hunt) -> Query {
    let mut query = named_query(inner, None, hunt, &inner.scope.defined);
    proof_decl! { let ghost of_defined = query; }
    if inner.scope.raw("timestamp") {
        query.gives("$time", "timestamp", Some(Kind::Time));
    }
    proof_decl! { let ghost timed = query; }
    proof! {
        assert forall|k: int| 0 <= k < of_defined.columns@.len() implies query.columns@[k]
            == of_defined.columns@[k] && #[trigger] query.kinds@[k] == of_defined.kinds@[k] by {
            if is_raw(inner.scope, "timestamp"@) {
                assert(query.columns@.drop_last()[k] == of_defined.columns@[k]);
                assert(query.kinds@.drop_last()[k] == of_defined.kinds@[k]);
            }
        }
    }
    if inner.scope.raw("message") {
        query.gives("message", "message", None);
    }
    proof! {
        assert forall|k: int| 0 <= k < timed.columns@.len() implies query.columns@[k]
            == timed.columns@[k] && #[trigger] query.kinds@[k] == timed.kinds@[k] by {
            if is_raw(inner.scope, "message"@) {
                assert(query.columns@.drop_last()[k] == timed.columns@[k]);
                assert(query.kinds@.drop_last()[k] == timed.kinds@[k]);
            }
        }
    }
    query
}
