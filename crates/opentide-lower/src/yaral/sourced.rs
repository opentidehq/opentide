//! Where the rows of each input come from: the source that the lowering takes for a variable is
//! the one that the meaning gives it (`reads::from_of`), in a query with no stage before it whose
//! reads say their sources plainly ([`sources_plain`]).
//!
//! The lowering goes by the first name of a path and the first source that it finds for a
//! variable, the meaning by the prefix of a path and `graph` before `detection`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Line, Part, Path, Query};
use vstd::prelude::*;

use super::fields::{Input, Source};
use super::fits::comes_from;
use super::meaning::asked::{From, Root};
use super::meaning::stages::reads::{
    Use, all_uses, crossed, from_of, is_table, parts_of, reading_parts, reads_root, table_var,
};
use super::parts::{children, lemma_preorder, preorder, preorders};
use super::query::{Root0, source_named, without_signs};
use super::read_vars::{has_use, lemma_uses_wanted, lists_plain};
use super::started::{all_differ, is_found, is_sourced, lemma_read_of, said_by};

verus! {

// ---- What is asked of a read
/// What a read may be asked about.
pub(super) ghost enum Want {
    /// It is of this variable.
    Of(Text),
    /// It is of this variable, and of a path whose first name says this source.
    From(Text, Root0),
    /// It is of this very path.
    Read(Path),
    /// It is read as a whole list: no part is one by itself.
    Listed,
    /// It is of a path, and not of the path's variable: nothing is.
    Misnamed,
    /// It is not as a read of a rule is ([`use_wanted`]).
    Misshapen,
}

/// The source that the first name of a path says, as the lowering takes it.
pub(super) open spec fn named_root(path: Path) -> Option<Root0> {
    source_named(
        if path.steps@.len() > 0 {
            Some(path.steps@[0])
        } else {
            None
        },
    )
}

/// Whether a read is what is wanted. Misshapen is a field of a variable that starts with `%`, a
/// column of a table whose name does, and `graph` or `detection` with no name behind it.
pub(super) open spec fn use_wanted(u: Use, w: Want) -> bool {
    match w {
        Want::Of(v) => u.var == v,
        Want::From(v, root) => u.var == v && (u.path matches Some(path) && named_root(path) == Some(
            root,
        )),
        Want::Read(path) => u.var == path.of@ && u.path == Some(path),
        Want::Listed => u.listed,
        Want::Misnamed => u.path matches Some(path) && u.var != path.of@,
        Want::Misshapen => match u.path {
            Some(path) => is_table(u.var) || (path.steps@.len() == 1 && named_root(path) is Some),
            None => u.var.len() > 1 && u.var[1] == '%',
        },
    }
}

/// Whether a part is such a read itself.
pub(super) open spec fn part_wanted(part: Part, w: Want) -> bool {
    match part.is {
        Kind::Field(path) => use_wanted(Use { var: path.of@, path: Some(path), listed: false }, w),
        Kind::Column(table, _) => use_wanted(
            Use { var: table_var(table@), path: None, listed: false },
            w,
        ),
        _ => false,
    }
}

/// Whether one of the first `n` of some parts is.
pub(super) open spec fn one_wanted(parts: Seq<Part>, n: int, w: Want) -> bool {
    exists|k: int| 0 <= k < n && part_wanted(#[trigger] parts[k], w)
}

/// Whether the code finds such a read in a part.
pub(super) open spec fn reads_wanted(part: Part, w: Want) -> bool {
    one_wanted(preorder(part), preorder(part).len() as int, w)
}

/// The same of the first `n` of some parts.
pub(super) open spec fn parts_wanted(parts: Seq<Part>, n: int, w: Want) -> bool {
    exists|k: int| 0 <= k < n && reads_wanted(#[trigger] parts[k], w)
}

/// The same of the first `n` of some lines.
pub(super) open spec fn lines_wanted(lines: Seq<Line>, n: int, w: Want) -> bool {
    exists|k: int|
        0 <= k < n && (said_by(#[trigger] lines[k]) matches Some(part) && reads_wanted(part, w))
}

/// The same of the first `n` of `match`.
pub(super) open spec fn match_wanted(query: Query, n: int, w: Want) -> bool {
    exists|k: int|
        0 <= k < n && parts_wanted(
            (#[trigger] query.matched@[k]).by@,
            query.matched@[k].by@.len() as int,
            w,
        )
}

/// The same of `events`, `match`, `outcome` and `condition`.
pub(super) open spec fn query_wanted(query: Query, w: Want) -> bool {
    ||| lines_wanted(query.events@, query.events@.len() as int, w)
    ||| lines_wanted(query.outcome@, query.outcome@.len() as int, w)
    ||| lines_wanted(query.condition@, query.condition@.len() as int, w)
    ||| match_wanted(query, query.matched@.len() as int, w)
}

pub(super) proof fn lemma_one_more_wanted(parts: Seq<Part>, n: int)
    requires
        0 <= n < parts.len(),
    ensures
        forall|w: Want| #[trigger]
            one_wanted(parts, n + 1, w) == (one_wanted(parts, n, w) || part_wanted(parts[n], w)),
{
    assert forall|w: Want| #[trigger]
        one_wanted(parts, n + 1, w) == (one_wanted(parts, n, w) || part_wanted(parts[n], w)) by {
        if one_wanted(parts, n, w) {
            let k = choose|k: int| 0 <= k < n && part_wanted(#[trigger] parts[k], w);
            assert(part_wanted(parts[k], w));
        }
        if one_wanted(parts, n + 1, w) {
            let k = choose|k: int| 0 <= k < n + 1 && part_wanted(#[trigger] parts[k], w);
            assert(k < n || k == n);
        }
    }
}

/// No read is wanted in a part that is none itself and has none right under it.
pub(super) proof fn lemma_none_wanted(part: Part, w: Want)
    requires
        !part_wanted(part, w),
        forall|i: int|
            0 <= i < children(part).len() ==> !reads_wanted(#[trigger] children(part)[i], w),
    ensures
        !reads_wanted(part, w),
{
    lemma_preorder(part);
    let all = preorder(part);
    if reads_wanted(part, w) {
        let k = choose|k: int| 0 <= k < all.len() && part_wanted(#[trigger] all[k], w);
        if k > 0 {
            assert(all[k] == preorders(children(part))[k - 1]);
            lemma_read_of(children(part), k - 1);
            let (i, n) = choose|i: int, n: int|
                0 <= i < children(part).len() && 0 <= n < preorder(children(part)[i]).len()
                    && #[trigger] preorder(children(part)[i])[n] == all[k];
            assert(part_wanted(preorder(children(part)[i])[n], w));
            assert(reads_wanted(children(part)[i], w));
        } else {
            assert(all[0] == part);
        }
    }
}

// ---- The query
/// Whether the reads of a query say their sources plainly, as those of a rule that the vendor
/// takes do: what it reads is all that is written in it (`read_vars::lists_plain`); no read is
/// misshapen ([`use_wanted`]); no table is crossed; and no variable is read both as
/// `graph.` and as `detection.`.
pub(super) open spec fn sources_plain(query: Query) -> bool {
    &&& lists_plain(query)
    &&& !has_use(all_uses(reading_parts(query) + parts_of(query.condition@)), Want::Misshapen)
    &&& forall|v: Text| #[trigger] crossed(query.events@).contains(v) ==> !is_table(v)
    &&& forall|v: Text|
        !(#[trigger] reads_root(query, v, Root::Graph) && reads_root(query, v, Root::Detection))
}

/// Whether each input has the source that the meaning gives its variable, in a query with no
/// stage before it.
pub(super) open spec fn inputs_sourced(query: Query, inputs: Seq<Input>) -> bool {
    forall|i: int|
        0 <= i < inputs.len() ==> comes_from(
            (#[trigger] inputs[i]).source,
            from_of(query, Set::empty(), inputs[i].var@),
        )
}

/// The same of some names with their sources.
pub(super) open spec fn names_sourced(query: Query, names: Seq<(String, Source)>) -> bool {
    forall|i: int|
        0 <= i < names.len() ==> comes_from(
            (#[trigger] names[i]).1,
            from_of(query, Set::empty(), names[i].0@),
        )
}

// ---- What is found
/// Whether a name was found with this source.
pub(super) open spec fn is_pair(
    found: Seq<(String, Option<Root0>)>,
    v: Text,
    root: Option<Root0>,
) -> bool {
    exists|k: int| 0 <= k < found.len() && (#[trigger] found[k]).0@ == v && found[k].1 == root
}

/// Whether a name has the source of a table just where it starts with `%`, and then one `%`.
pub(super) open spec fn shaped(v: Text, root: Option<Root0>) -> bool {
    &&& is_table(v) == (root == Some(Root0::Table))
    &&& is_table(v) && v.len() > 1 ==> v[1] != '%'
}

/// Whether each found name is.
pub(super) open spec fn all_shaped(found: Seq<(String, Option<Root0>)>) -> bool {
    forall|k: int| 0 <= k < found.len() ==> shaped((#[trigger] found[k]).0@, found[k].1)
}

/// Whether no name was found both with `graph` and with `detection`.
pub(super) open spec fn one_way(found: Seq<(String, Option<Root0>)>) -> bool {
    forall|v: Text|
        !(#[trigger] is_pair(found, v, Some(Root0::Graph)) && is_pair(
            found,
            v,
            Some(Root0::Detection),
        ))
}

/// Where the rows of a name come from, by what was found of it.
pub(super) open spec fn from_found(found: Seq<(String, Option<Root0>)>, v: Text) -> From {
    if is_table(v) {
        From::Table(v.skip(1))
    } else if is_pair(found, v, Some(Root0::Graph)) {
        From::Graph
    } else if is_pair(found, v, Some(Root0::Detection)) {
        From::Detections
    } else {
        From::Events
    }
}

/// One name more.
pub(super) proof fn lemma_one_pair(
    had: Seq<(String, Option<Root0>)>,
    now: Seq<(String, Option<Root0>)>,
)
    requires
        now.len() == had.len() + 1,
        now.drop_last() == had,
    ensures
        forall|v: Text, o: Option<Root0>| #[trigger]
            is_pair(now, v, o) == (is_pair(had, v, o) || (now.last().0@ == v && now.last().1 == o)),
        all_shaped(now) == (all_shaped(had) && shaped(now.last().0@, now.last().1)),
{
    assert forall|k: int| 0 <= k < had.len() implies #[trigger] had[k] == now[k] by {
        assert(now.drop_last()[k] == now[k]);
    }
    assert forall|v: Text, o: Option<Root0>| #[trigger]
        is_pair(now, v, o) == (is_pair(had, v, o) || (now.last().0@ == v && now.last().1 == o)) by {
        if is_pair(had, v, o) {
            let k = choose|k: int|
                0 <= k < had.len() && (#[trigger] had[k]).0@ == v && had[k].1 == o;
            assert(now[k].0@ == v);
        }
        if is_pair(now, v, o) {
            let k = choose|k: int|
                0 <= k < now.len() && (#[trigger] now[k]).0@ == v && now[k].1 == o;
            if k < had.len() {
                assert(had[k].0@ == v);
            }
        }
        if now.last().0@ == v && now.last().1 == o {
            assert(now[now.len() - 1].0@ == v);
        }
    }
    if all_shaped(now) {
        assert(shaped(now[now.len() - 1].0@, now[now.len() - 1].1));
        assert forall|k: int| 0 <= k < had.len() implies shaped(
            (#[trigger] had[k]).0@,
            had[k].1,
        ) by {
            assert(shaped(now[k].0@, now[k].1));
        }
    }
    if all_shaped(had) && shaped(now.last().0@, now.last().1) {
        assert forall|k: int| 0 <= k < now.len() implies shaped(
            (#[trigger] now[k]).0@,
            now[k].1,
        ) by {
            if k < had.len() {
                assert(had[k] == now[k]);
            }
        }
    }
}

/// The name of a table without the `%` before it.
pub(super) proof fn lemma_one_sign(name: Text, rest: Text)
    requires
        without_signs(name, rest),
        is_table(name),
        name.len() > 1 ==> name[1] != '%',
    ensures
        rest == name.skip(1),
{
    let n = choose|n: int|
        0 <= n <= name.len() && rest == #[trigger] name.skip(n) && (forall|k: int|
            0 <= k < n ==> name[k] == '%') && (rest.len() > 0 ==> rest[0] != '%');
    if n == 0 {
        assert(rest =~= name);
    }
    if n > 1 {
        assert(name[1] == '%');
    }
}

// ---- The sources of the names
/// Where the rows of a name come from by one thing that was found of it.
pub(super) open spec fn from_one(v: Text, root: Option<Root0>) -> From {
    match root {
        Some(Root0::Graph) => From::Graph,
        Some(Root0::Detection) => From::Detections,
        Some(Root0::Table) => From::Table(v.skip(1)),
        None => From::Events,
    }
}

/// Whether each name has the source that some found names give it.
pub(super) open spec fn names_found(
    names: Seq<(String, Source)>,
    found: Seq<(String, Option<Root0>)>,
) -> bool {
    forall|i: int|
        0 <= i < names.len() ==> comes_from((#[trigger] names[i]).1, from_found(found, names[i].0@))
}

/// What one more found name changes, where its own source is `own`.
proof fn lemma_from_next(found: Seq<(String, Option<Root0>)>, n: int, own: Source, was: Source)
    requires
        0 <= n < found.len(),
        shaped(found[n].0@, found[n].1),
        one_way(found),
        comes_from(own, from_one(found[n].0@, found[n].1)),
    ensures
        forall|v: Text|
            v != found[n].0@ ==> #[trigger] from_found(found.take(n + 1), v) == from_found(
                found.take(n),
                v,
            ),
        !is_found(found.take(n), found[n].0@) ==> comes_from(
            own,
            from_found(found.take(n + 1), found[n].0@),
        ),
        comes_from(was, from_found(found.take(n), found[n].0@)) && is_found(
            found.take(n),
            found[n].0@,
        ) ==> comes_from(
            if was is Events && !(own is Events) {
                own
            } else {
                was
            },
            from_found(found.take(n + 1), found[n].0@),
        ),
{
    let (had, now) = (found.take(n), found.take(n + 1));
    assert(now.drop_last() =~= had);
    assert(now.last() == found[n]);
    lemma_one_pair(had, now);
    let v = found[n].0@;
    assert(!is_found(had, v) ==> forall|o: Option<Root0>| !#[trigger] is_pair(had, v, o)) by {
        assert forall|o: Option<Root0>| #[trigger] is_pair(had, v, o) implies is_found(had, v) by {
            let k = choose|k: int|
                0 <= k < had.len() && (#[trigger] had[k]).0@ == v && had[k].1 == o;
            assert(had[k].0@ == v);
        }
    }
    assert forall|root: Option<Root0>| #[trigger] is_pair(now, v, root) implies is_pair(
        found,
        v,
        root,
    ) by {
        let k = choose|k: int|
            0 <= k < now.len() && (#[trigger] now[k]).0@ == v && now[k].1 == root;
        assert(found[k] == now[k]);
    }
}

/// A name that was there keeps its source, but for one of events that now says another.
pub(super) proof fn lemma_name_again(
    found: Seq<(String, Option<Root0>)>,
    n: int,
    had: Seq<(String, Source)>,
    now: Seq<(String, Source)>,
    at: int,
    own: Source,
)
    requires
        0 <= n < found.len(),
        shaped(found[n].0@, found[n].1),
        one_way(found),
        comes_from(own, from_one(found[n].0@, found[n].1)),
        names_found(had, found.take(n)),
        all_differ(had),
        0 <= at < had.len(),
        had[at].0@ == found[n].0@,
        is_found(found.take(n), found[n].0@),
        if had[at].1 is Events && !(own is Events) {
            &&& now.len() == had.len()
            &&& forall|i: int| 0 <= i < had.len() && i != at ==> #[trigger] now[i] == had[i]
            &&& now[at].0@ == found[n].0@
            &&& now[at].1 == own
        } else {
            now == had
        },
    ensures
        names_found(now, found.take(n + 1)),
{
    lemma_from_next(found, n, own, had[at].1);
    assert forall|i: int| 0 <= i < now.len() implies comes_from(
        (#[trigger] now[i]).1,
        from_found(found.take(n + 1), now[i].0@),
    ) by {
        assert(comes_from(had[i].1, from_found(found.take(n), had[i].0@)));
        if i != at {
            assert(now[i] == had[i]);
            if i < at {
                assert(had[i].0@ != had[at].0@);
            } else {
                assert(had[at].0@ != had[i].0@);
            }
        }
    }
}

/// A new name has the source of what was found of it.
pub(super) proof fn lemma_name_first(
    found: Seq<(String, Option<Root0>)>,
    n: int,
    had: Seq<(String, Source)>,
    one: (String, Source),
)
    requires
        0 <= n < found.len(),
        shaped(found[n].0@, found[n].1),
        one_way(found),
        comes_from(one.1, from_one(found[n].0@, found[n].1)),
        names_found(had, found.take(n)),
        !is_sourced(had, one.0@),
        !is_found(found.take(n), one.0@),
        one.0@ == found[n].0@,
    ensures
        names_found(had.push(one), found.take(n + 1)),
{
    lemma_from_next(found, n, one.1, one.1);
    let now = had.push(one);
    assert forall|i: int| 0 <= i < now.len() implies comes_from(
        (#[trigger] now[i]).1,
        from_found(found.take(n + 1), now[i].0@),
    ) by {
        if i < had.len() {
            assert(now[i] == had[i]);
            assert(had[i].0@ != one.0@);
        }
    }
}

// ---- What the meaning says
/// A path that is no bare name says the same source by its prefix as by its first name.
proof fn lemma_prefix_named(path: Path)
    requires
        !(path.steps@.len() == 1 && named_root(path) is Some),
    ensures
        (super::meaning::fields::prefix(super::meaning::fields::steps_of(path)) == Some(
            Root::Graph,
        )) == (named_root(path) == Some(Root0::Graph)),
        (super::meaning::fields::prefix(super::meaning::fields::steps_of(path)) == Some(
            Root::Detection,
        )) == (named_root(path) == Some(Root0::Detection)),
{
    reveal_strlit("udm");
    reveal_strlit("graph");
    reveal_strlit("detection");
    assert("udm"@.len() == 3 && "graph"@.len() == 5 && "detection"@.len() == 9);
    let steps = super::meaning::fields::steps_of(path);
    assert(steps.len() == path.steps@.len());
    if path.steps@.len() > 0 {
        assert(steps[0] == super::meaning::fields::step_of(path.steps@[0]));
    }
}

/// So the meaning reads a variable as `graph.` or `detection.` where the code does.
pub(super) proof fn lemma_root_read(query: Query, v: Text)
    requires
        lists_plain(query),
        !has_use(all_uses(reading_parts(query) + parts_of(query.condition@)), Want::Misshapen),
        query.matched@.len() <= 1,
    ensures
        reads_root(query, v, Root::Graph) == query_wanted(query, Want::From(v, Root0::Graph)),
        reads_root(query, v, Root::Detection) == query_wanted(
            query,
            Want::From(v, Root0::Detection),
        ),
{
    let read = all_uses(reading_parts(query) + parts_of(query.condition@));
    lemma_uses_wanted(query, Want::From(v, Root0::Graph));
    lemma_uses_wanted(query, Want::From(v, Root0::Detection));
    assert forall|i: int| 0 <= i < read.len() implies match (#[trigger] read[i]).path {
        Some(path) => {
            &&& (super::meaning::fields::prefix(super::meaning::fields::steps_of(path)) == Some(
                Root::Graph,
            )) == (named_root(path) == Some(Root0::Graph))
            &&& (super::meaning::fields::prefix(super::meaning::fields::steps_of(path)) == Some(
                Root::Detection,
            )) == (named_root(path) == Some(Root0::Detection))
        },
        None => true,
    } by {
        assert(!use_wanted(read[i], Want::Misshapen));
        if let Some(path) = read[i].path {
            lemma_prefix_named(path);
        }
    }
    assert(reads_root(query, v, Root::Graph) == has_use(read, Want::From(v, Root0::Graph))) by {
        if reads_root(query, v, Root::Graph) {
            let i = choose|i: int|
                0 <= i < read.len() && (#[trigger] read[i]).var == v && match read[i].path {
                    Some(path) => super::meaning::fields::prefix(
                        super::meaning::fields::steps_of(path),
                    ) == Some(Root::Graph),
                    None => false,
                };
            assert(use_wanted(read[i], Want::From(v, Root0::Graph)));
        }
        if has_use(read, Want::From(v, Root0::Graph)) {
            let i = choose|i: int|
                0 <= i < read.len() && use_wanted(#[trigger] read[i], Want::From(v, Root0::Graph));
            assert(read[i].var == v);
        }
    }
    assert(reads_root(query, v, Root::Detection) == has_use(read, Want::From(v, Root0::Detection)))
        by {
        if reads_root(query, v, Root::Detection) {
            let i = choose|i: int|
                0 <= i < read.len() && (#[trigger] read[i]).var == v && match read[i].path {
                    Some(path) => super::meaning::fields::prefix(
                        super::meaning::fields::steps_of(path),
                    ) == Some(Root::Detection),
                    None => false,
                };
            assert(use_wanted(read[i], Want::From(v, Root0::Detection)));
        }
        if has_use(read, Want::From(v, Root0::Detection)) {
            let i = choose|i: int|
                0 <= i < read.len() && use_wanted(
                    #[trigger] read[i],
                    Want::From(v, Root0::Detection),
                );
            assert(read[i].var == v);
        }
    }
}

/// So what is found of the reads of such a query is shaped, has no name both ways, and gives each
/// name the source that the meaning does.
pub(super) proof fn lemma_found_sources(query: Query, found: Seq<(String, Option<Root0>)>)
    requires
        sources_plain(query),
        query.matched@.len() <= 1,
        forall|v: Text, root: Root0|
            root != Root0::Table ==> #[trigger] is_pair(found, v, Some(root)) == query_wanted(
                query,
                Want::From(v, root),
            ),
    ensures
        one_way(found),
        forall|v: Text| #[trigger] from_found(found, v) == from_of(query, Set::empty(), v),
{
    assert forall|v: Text| #[trigger]
        is_pair(found, v, Some(Root0::Graph)) == reads_root(query, v, Root::Graph) by {
        lemma_root_read(query, v);
    }
    assert forall|v: Text| #[trigger]
        is_pair(found, v, Some(Root0::Detection)) == reads_root(query, v, Root::Detection) by {
        lemma_root_read(query, v);
    }
    assert forall|v: Text| #[trigger] from_found(found, v) == from_of(query, Set::empty(), v) by {}
}

} // verus!
