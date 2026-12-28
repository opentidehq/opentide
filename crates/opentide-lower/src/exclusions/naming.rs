//! The naming itself: a module's JSON with each part of an exclusion by the exclusion's
//! name, every place in the author's query, and two filters of one that asks tests of both.
//!
//! What is proved: a predicate, a term and a source keep their canonical form
//! ([`Added::renamed`]), and of a chain of filters over a source or a lookup table is
//! proved what `related` says. Of the other plans it says nothing.

#[cfg(verus_keep_ghost)]
use opentide_core::stitched::{Piece, holds};
use opentide_core::stitched::{Place, Whose, place};
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{canonical, get, member, says_nothing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use vstd::prelude::*;

use super::Added;
#[cfg(verus_keep_ghost)]
use super::noted::{
    is_kept, lemma_note, lemma_note_gone, lemma_nothing, lemma_one_list, lemma_one_object,
    lemma_said, members_say, value_says,
};
#[cfg(verus_keep_ghost)]
use super::related::{
    divides, gathers, is_a, lemma_divides_none, lemma_divides_one, lemma_gathers_said,
    lemma_inside, plans_related, plans_say, related, rest_stays, same_said, stays,
};
use crate::form::{Json, copy, int, list, object, text, under};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_json, lemma_under, listed, members_of};

/// What a part of the module is a part of.
#[verus_verify]
pub(super) enum Of {
    /// The author's query, or something around all of it: its place there.
    Query(usize, usize),
    /// One exclusion.
    Entry(usize),
    /// What joins these exclusions to the query, and nothing of the query.
    Entries(Vec<usize>),
}

verus! {

/// The names of keys, letter by letter.
proof fn letters()
    ensures
        "node"@ != "input"@,
        "node"@ != "where"@,
        "input"@ != "where"@,
        "filter"@ != "source"@,
        "filter"@ != "reference"@,
        !says_nothing("node"@),
        !says_nothing("input"@),
        !says_nothing("where"@),
        !says_nothing("all"@),
        !is_kept("all"@),
        "at"@ != "all"@,
        "from"@ != "node"@,
        "from"@ != "input"@,
        "from"@ != "where"@,
        "via"@ != "node"@,
        "via"@ != "input"@,
        "via"@ != "where"@,
        "at"@ != "node"@,
        "at"@ != "input"@,
        "at"@ != "where"@,
        says_nothing("at"@),
        says_nothing("via"@),
        !is_kept("at"@),
        !is_kept("via"@),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("where");
    reveal_strlit("filter");
    reveal_strlit("source");
    reveal_strlit("reference");
    reveal_strlit("all");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("from");
    reveal_strlit("written");
    reveal_strlit("reason");
    reveal_strlit("plans");
    reveal_strlit("tokenizers");
    reveal_strlit("names");
    reveal_strlit("const");
    reveal_strlit("example");
    reveal_strlit("empty");
}

/// A place as a module writes it.
spec fn place_json(start: usize, end: usize) -> formal::Json {
    formal::Json::List(seq![formal::Json::Int(start as int), formal::Json::Int(end as int)])
}

/// Whether the bytes from `start` to `end` are all this exclusion's.
pub(super) open(super) spec fn adds(
    pieces: Seq<Piece>,
    start: usize,
    end: usize,
    n: usize,
) -> bool {
    exists|i: int|
        0 <= i < pieces.len() && holds(#[trigger] pieces[i], start, end) && pieces[i].of
            == Whose::Entry(n)
}

/// Whether a part has this place.
spec fn stands(j: formal::Json, start: usize, end: usize) -> bool {
    get(j, "at"@) == Some(place_json(start, end))
}

/// Whether a place goes from where the first of some parts starts to where the last one
/// ends.
spec fn bounds(parts: Seq<Json>, first: usize, last: usize) -> bool {
    &&& forall|i: int, start: usize, end: usize|
        0 <= i < parts.len() && !is_nowhere(parts[i]) && #[trigger] stands(
            json(parts[i]),
            start,
            end,
        ) ==> first <= start && end <= last
    &&& exists|i: int, end: usize|
        0 <= i < parts.len() && #[trigger] stands(json(parts[i]), first, end)
    &&& exists|i: int, start: usize|
        0 <= i < parts.len() && #[trigger] stands(json(parts[i]), start, last)
}

/// Whether a part has no place, or one with a number that 64 bits do not hold, which no
/// text has.
spec fn is_nowhere(part: Json) -> bool {
    ||| forall|start: usize, end: usize| !#[trigger] stands(json(part), start, end)
    ||| exists|at: Json| #[trigger] has_huge(at) && get(json(part), "at"@) == Some(json(at))
}

/// Whether an end of a place is such a number.
spec fn has_huge(at: Json) -> bool {
    at.kind matches Is::List(ends) && exists|i: int|
        0 <= i < ends@.len() && (#[trigger] ends@[i]).kind is Huge
}

/// A part has one place.
proof fn lemma_one_place(j: formal::Json, a: usize, b: usize, c: usize, d: usize)
    requires
        stands(j, a, b),
        stands(j, c, d),
    ensures
        a == c && b == d,
{
    assert(place_json(a, b)->List_0[0] == place_json(c, d)->List_0[0]);
    assert(place_json(a, b)->List_0[1] == place_json(c, d)->List_0[1]);
}

/// One more part, with no place, changes nothing.
proof fn lemma_bounds_none(parts: Seq<Json>, n: int, first: usize, last: usize)
    requires
        0 <= n < parts.len(),
        bounds(parts.take(n), first, last),
        is_nowhere(parts[n]),
    ensures
        bounds(parts.take(n + 1), first, last),
{
    let (x, y) = (parts.take(n), parts.take(n + 1));
    assert forall|i: int, start: usize, end: usize|
        0 <= i < y.len() && !is_nowhere(y[i]) && #[trigger] stands(
            json(y[i]),
            start,
            end,
        ) implies first <= start && end <= last by {
        if i < n {
            assert(stands(json(x[i]), start, end));
        }
    }
    let (i, end) = choose|i: int, end: usize|
        0 <= i < x.len() && #[trigger] stands(json(x[i]), first, end);
    assert(stands(json(y[i]), first, end));
    let (k, start) = choose|k: int, start: usize|
        0 <= k < x.len() && #[trigger] stands(json(x[k]), start, last);
    assert(stands(json(y[k]), start, last));
}

/// One more part, with a place, widens the whole.
proof fn lemma_bounds(
    parts: Seq<Json>,
    n: int,
    was: Option<(usize, usize)>,
    start: usize,
    end: usize,
)
    requires
        0 <= n < parts.len(),
        stands(json(parts[n]), start, end),
        match was {
            None => forall|k: int| 0 <= k < n ==> #[trigger] is_nowhere(parts[k]),
            Some((first, last)) => bounds(parts.take(n), first, last),
        },
    ensures
        match was {
            None => bounds(parts.take(n + 1), start, end),
            Some((first, last)) => bounds(
                parts.take(n + 1),
                if start < first {
                    start
                } else {
                    first
                },
                if end > last {
                    end
                } else {
                    last
                },
            ),
        },
{
    let (x, y) = (parts.take(n), parts.take(n + 1));
    let (low, high) = match was {
        None => (start, end),
        Some((first, last)) => (
            if start < first {
                start
            } else {
                first
            },
            if end > last {
                end
            } else {
                last
            },
        ),
    };
    assert(stands(json(y[n]), start, end));
    assert forall|i: int, a: usize, b: usize|
        0 <= i < y.len() && !is_nowhere(y[i]) && #[trigger] stands(json(y[i]), a, b) implies low
        <= a && b <= high by {
        if i < n {
            assert(y[i] == parts[i]);
            if was is Some {
                assert(stands(json(x[i]), a, b));
            }
        } else {
            lemma_one_place(json(y[n]), start, end, a, b);
        }
    }
    if was is Some {
        let (first, last) = was->0;
        let (i, e) = choose|i: int, e: usize|
            0 <= i < x.len() && #[trigger] stands(json(x[i]), first, e);
        assert(stands(json(y[i]), first, e));
        let (k, s) = choose|k: int, s: usize|
            0 <= k < x.len() && #[trigger] stands(json(x[k]), s, last);
        assert(stands(json(y[k]), s, last));
    }
}

/// Whether a part has a place, and what stands there is all this exclusion's.
spec fn is_all_of(pieces: Seq<Piece>, j: formal::Json, n: usize) -> bool {
    exists|start: usize, end: usize|
        get(j, "at"@) == Some(#[trigger] place_json(start, end)) && adds(pieces, start, end, n)
}

/// The exclusions that name a part that is of `of`.
spec fn naming(of: Option<&Of>, is_node: bool, inside: bool) -> Seq<usize> {
    match of {
        Some(Of::Entry(n)) if !inside => seq![*n],
        Some(Of::Entries(all)) if !inside && is_node => all@,
        _ => Seq::empty(),
    }
}

/// The values of some JSON.
spec fn values(of: Seq<Json>) -> Seq<formal::Json> {
    of.map_values(|j: Json| json(j))
}

/// Whether none of some members has a key of a filter.
spec fn beside_a_filter(of: Seq<(String, Json)>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).0@ != "node"@ && of[i].0@ != "input"@ && of[i].0@
            != "where"@
}

/// Whether what was found last under a name is what is there among the first members.
spec fn found(of: Seq<(Seq<char>, formal::Json)>, name: Seq<char>, v: Option<Json>) -> bool {
    match v {
        Some(v) => member(of, name) == Some(json(v)),
        None => member(of, name) is None,
    }
}

/// What the members are with one more.
proof fn lemma_more(of: Seq<(Seq<char>, formal::Json)>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        of.take(i + 1).last() == of[i],
        of.take(i + 1).drop_last() == of.take(i),
{
    assert(of.take(i + 1).drop_last() =~= of.take(i));
}

/// A filter's three keys, before all others, are found there.
proof fn lemma_filter_keys(all: Seq<(String, Json)>)
    requires
        all.len() >= 3,
        all[0].0@ == "node"@,
        all[1].0@ == "input"@,
        all[2].0@ == "where"@,
        beside_a_filter(all.skip(3)),
    ensures
        member(members_of(all), "node"@) == Some(json(all[0].1)),
        member(members_of(all), "input"@) == Some(json(all[1].1)),
        member(members_of(all), "where"@) == Some(json(all[2].1)),
{
    letters();
    let of = members_of(all);
    assert forall|i: int| 3 <= i < of.len() implies (#[trigger] of[i]).0 != "node"@ && of[i].0
        != "input"@ && of[i].0 != "where"@ by {
        assert(all.skip(3)[i - 3] == all[i]);
    }
    lemma_under(of, "node"@, 0);
    lemma_under(of, "input"@, 1);
    lemma_under(of, "where"@, 2);
}

} // verus!

#[verus_verify]
impl Of {
    /// Whether it is of nothing but exclusions.
    #[verus_spec(r => ensures r == !(self is Query))]
    const fn is_added(&self) -> bool {
        !matches!(self, Self::Query(..))
    }

    /// The exclusions, when it is of nothing else.
    #[verus_spec(r => ensures r is Some == !(self is Query))]
    pub(super) fn entries(self) -> Option<Vec<usize>> {
        match self {
            Self::Query(..) => None,
            Self::Entry(n) => Some(vec![n]),
            Self::Entries(all) => Some(all),
        }
    }
}

/// Whether a number is among some.
#[verus_spec(r => ensures r == of@.contains(n))]
fn has(of: &[usize], n: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> of@[k] != n,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == n {
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Added<'_> {
    /// Whose the bytes from `start` to `end` of the compiled query are. They are one
    /// exclusion's only where all of them are.
    #[verus_spec(r =>
        ensures
            r matches Of::Entry(n) ==> adds(self.pieces@, start, end, n),
    )]
    pub(super) fn owner(&self, start: usize, end: usize) -> Of {
        match place(self.pieces, start, end) {
            Place::Query(from, to) => return Of::Query(from, to),
            Place::Entry(n) => return Of::Entry(n),
            Place::Across => {}
        }
        // From the first byte of the query it has to the last.
        let mut of_query: Option<(usize, usize)> = None;
        let mut of_entries: Vec<usize> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.pieces@.len(),
            decreases self.pieces@.len() - i,
        ))]
        while i < self.pieces.len() {
            let piece = self.pieces[i];
            i += 1;
            let from = if start < piece.start {
                piece.start
            } else {
                start
            };
            let to = if piece.end < end { piece.end } else { end };
            if from >= to {
                continue;
            }
            match piece.of {
                Whose::Entry(n) => {
                    if !has(&of_entries, n) {
                        of_entries.push(n);
                    }
                }
                Whose::Query(_) => {
                    if let Place::Query(from, to) = place(self.pieces, from, to) {
                        of_query = match of_query {
                            Some((first, _)) => Some((first, to)),
                            None => Some((from, to)),
                        };
                    }
                }
            }
        }
        if let Some((from, to)) = of_query {
            return Of::Query(from, to);
        }
        if of_entries.is_empty() {
            // The words that join the entries are of all of them.
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= self.entries@.len(),
                decreases self.entries@.len() - n,
            ))]
            while n < self.entries.len() {
                of_entries.push(n);
                n += 1;
            }
        }
        Of::Entries(of_entries)
    }

    /// Whose a part is, when it has a place.
    #[verus_spec(r =>
        ensures
            r matches Some(Of::Entry(n)) ==> is_all_of(self.pieces@, json(*part), n),
            r is Some ==> exists|start: usize, end: usize| get(json(*part), "at"@) == Some(#[trigger] place_json(start, end)),
    )]
    fn of(&self, part: &Json) -> Option<Of> {
        let (start, end) = place_of(part)?;
        Some(self.owner(start, end))
    }

    /// The same; a filter without a place is where its test is.
    #[verus_spec(r =>
        ensures
            r matches Some(Of::Entry(n)) ==> is_all_of(self.pieces@, json(*part), n)
                || is_a(json(*part), "filter"@) && (get(json(*part), "where"@) matches Some(test)
                    && is_all_of(self.pieces@, test, n)),
    )]
    fn of_part(&self, part: &Json) -> Option<Of> {
        let of = self.of(part);
        if of.is_some() || !is_node(part, "filter") {
            return of;
        }
        match under(part, "where") {
            Some(test) if self.is_added(test) => self.of(test),
            _ => None,
        }
    }

    /// Whether a part has a place, and is of nothing but exclusions.
    #[verus_spec(r =>
        ensures
            r ==> exists|start: usize, end: usize| get(json(*part), "at"@) == Some(#[trigger] place_json(start, end)),
    )]
    fn is_added(&self, part: &Json) -> bool {
        match self.of(part) {
            Some(of) => of.is_added(),
            None => false,
        }
    }

    /// The tests of the query and those of its exclusions, where a filter that asks
    /// both can be made into two.
    #[verus_spec(r =>
        ensures
            r matches Some((asked, excluded)) ==> get(json(*test), "all"@) matches Some(formal::Json::List(all))
                && divides(all, values(asked@), values(excluded@)) && asked@.len() > 0 && excluded@.len() > 0,
    )]
    fn parts(&self, test: &Json) -> Option<(Vec<Json>, Vec<Json>)> {
        let all = under(test, "all")?;
        let Is::List(tests) = &all.kind else {
            return None;
        };
        let (mut asked, mut excluded): (Vec<Json>, Vec<Json>) = (Vec::new(), Vec::new());
        proof! {
            lemma_json(*all);
            assert(values(tests@).take(0) =~= Seq::empty());
            assert(values(asked@) =~= Seq::empty());
            assert(values(excluded@) =~= Seq::empty());
            lemma_divides_none();
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= tests@.len(),
                divides(values(tests@).take(i as int), values(asked@), values(excluded@)),
            decreases tests@.len() - i,
        ))]
        while i < tests.len() {
            let one = &tests[i];
            proof! {
                let before = values(tests@).take(i as int);
                lemma_divides_one(before, values(asked@), values(excluded@), json(*one));
                assert(values(tests@).take(i + 1) =~= before.push(json(*one)));
            }
            proof_decl! { let ghost (a, b) = (asked@, excluded@); }
            if self.is_added(one) {
                if may_stop(one) {
                    return None;
                }
                excluded.push(copy(one));
                proof! { assert(values(excluded@) =~= values(b).push(json(*one))); }
            } else {
                asked.push(copy(one));
                proof! { assert(values(asked@) =~= values(a).push(json(*one))); }
            }
            i += 1;
        }
        proof! { assert(values(tests@).take(i as int) =~= values(tests@)); }
        if asked.is_empty() || excluded.is_empty() {
            return None;
        }
        Some((asked, excluded))
    }

    /// The exclusions that name a part that is of `of`: all of a node, but of any other
    /// part one, and none within a part that has the name.
    #[verus_spec(r =>
        ensures
            r@ == naming(of, is_node, inside),
    )]
    fn names(of: Option<&Of>, is_node: bool, inside: bool) -> Vec<usize> {
        if inside {
            return Vec::new();
        }
        match of {
            Some(Of::Entry(n)) => vec![*n],
            Some(Of::Entries(all)) => {
                if is_node {
                    all.clone()
                } else {
                    Vec::new()
                }
            }
            _ => Vec::new(),
        }
    }

    /// A part with its place, and those of the parts in it, in the author's query, or,
    /// for a node and the whole of what one exclusion gives, with the exclusion's name.
    /// `inside` is whether a part around this one has that name already, `still` whether
    /// it is no plan, nor holds one whose filters are to be told apart: then it says just
    /// what it said.
    #[verus_spec(r =>
        ensures
            still ==> same_said(json(part), json(r)),
            !still ==> related(json(part), json(r)),
        decreases (!still) as int, json(part), 1int,
    )]
    pub(super) fn renamed(&self, part: Json, inside: bool, still: bool) -> Json {
        proof! { letters(); lemma_json(part); }
        if !still && is_node(&part, "filter") {
            return self.filter(part, inside);
        }
        let same = still || is_node(&part, "source") || is_node(&part, "reference");
        let node = under(&part, "node").is_some();
        let of = self.of_part(&part);
        let named = Self::names(of.as_ref(), node, inside);
        let inside = inside || (!node && !named.is_empty());
        proof_decl! { let ghost j = json(part); }
        let at = part.at;
        let kind = match part.kind {
            Is::List(items) => {
                let mut all: Vec<Json> = Vec::with_capacity(items.len());
                #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                    invariant
                        iter.seq() == items@,
                        j == json(part),
                        still ==> same,
                        j == listed(items@),
                        all@.len() == iter.index(),
                        same ==> forall|k: int| 0 <= k < all@.len() ==> canonical(json(#[trigger] all@[k])) == canonical(j->List_0[k]),
                ))]
                for item in items {
                    proof! { assert(j->List_0[iter.index() as int] == json(item)); }
                    all.push(self.renamed(item, inside, same));
                }
                proof! {
                    if same {
                        lemma_one_list(j->List_0, listed(all@)->List_0);
                    }
                }
                Is::List(all)
            }
            Is::Object(members) => {
                let all = self.members(members, of.as_ref(), &named, inside, same);
                proof! {
                    if same {
                        lemma_one_object(members_of(members@), members_of(all@));
                        assert(j == formal::Json::Object(members_of(members@)));
                    }
                }
                Is::Object(all)
            }
            kind => kind,
        };
        let r = Json { at, kind };
        proof! { lemma_json(r); }
        r
    }

    /// The members of a part that is of `of`, each with the parts in it named, and its
    /// own notes: its place, or `named` first in its `via`.
    #[verus_spec(r =>
        ensures
            still ==> members_say(members_of(members@), members_of(r@)),
        decreases (!still) as int, formal::Json::Object(members_of(members@)), 0int,
    )]
    fn members(
        &self,
        members: Vec<(String, Json)>,
        of: Option<&Of>,
        named: &[usize],
        inside: bool,
        still: bool,
    ) -> Vec<(String, Json)> {
        let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
        let mut has_via = false;
        proof_decl! {
            let ghost before = members_of(members@);
            let ghost whole = formal::Json::Object(before);
        }
        proof! {
            letters();
            assert(before.take(0) =~= Seq::empty());
            assert(members_of(all@) =~= Seq::empty());
            lemma_nothing();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == members@,
                before == members_of(members@),
                whole == formal::Json::Object(before),
                still ==> members_say(before.take(iter.index() as int), members_of(all@)),
        ))]
        for (name, one) in members {
            proof_decl! {
                let ghost i = iter.index() as int;
                let ghost was = all@;
                let ghost first = before.take(i);
            }
            proof! {
                letters();
                assert(before[i] == (name@, json(one)));
                assert(before.take(i + 1) =~= first.push(before[i]));
                assert(is_smaller_than_lexicographic((whole->Object_0[i].1,), (whole,)));
                if still {
                    lemma_note_gone(first, members_of(was), before[i]);
                }
            }
            if name.as_str() == "at" || name.as_str() == "via" {
                has_via = has_via || name.as_str() == "via";
                if let Some(note) = self.note(name, one, of, named, inside) {
                    proof! {
                        if still {
                            lemma_note(first.push(before[i]), members_of(was), (note.0@, json(note.1)));
                        }
                    }
                    all.push(note);
                    proof! { assert(members_of(all@) =~= members_of(was).push((note.0@, json(note.1)))); }
                }
            } else {
                let value = if is_name_or_data(&name) {
                    one
                } else {
                    self.renamed(one, inside, still)
                };
                proof! {
                    if still {
                        lemma_said(first, members_of(was), name@, before[i].1, json(value));
                    }
                }
                all.push((name, value));
                proof! { assert(members_of(all@) =~= members_of(was).push((name@, json(value)))); }
            }
        }
        proof! { assert(before.take(before.len() as int) =~= before); }
        if let Some(via) = self.via(named, has_via) {
            proof_decl! { let ghost was = all@; }
            proof! {
                letters();
                if still {
                    lemma_note(before, members_of(was), (via.0@, json(via.1)));
                }
            }
            all.push(via);
            proof! { assert(members_of(all@) =~= members_of(was).push((via.0@, json(via.1)))); }
        }
        all
    }

    /// A filter of a plan with its exclusions named, as two filters where it asks tests
    /// of the query and of its exclusions, and none can stop the run.
    #[verus_spec(r =>
        requires
            is_a(json(part), "filter"@),
        ensures
            related(json(part), json(r)),
        decreases 1int, json(part), 0int,
    )]
    fn filter(&self, part: Json, inside: bool) -> Json {
        proof_decl! { let ghost j = json(part); }
        proof! { letters(); lemma_json(part); }
        let at = part.at;
        let Is::Object(members) = part.kind else {
            return part;
        };
        let mut input: Option<Json> = None;
        let mut test: Option<Json> = None;
        let mut rest: Vec<(String, Json)> = Vec::new();
        proof_decl! { let ghost of = members_of(members@); }
        proof! { assert(of.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == members@,
                of == members_of(members@),
                found(of.take(iter.index() as int), "input"@, input),
                found(of.take(iter.index() as int), "where"@, test),
                beside_a_filter(rest@),
        ))]
        for (name, one) in members {
            proof! {
                letters();
                lemma_more(of, iter.index() as int);
                assert(of[iter.index() as int] == (name@, json(one)));
            }
            if name.as_str() == "input" {
                input = Some(one);
            } else if name.as_str() == "where" {
                test = Some(one);
            } else if name.as_str() != "node" {
                rest.push((name, one));
            }
        }
        proof! { assert(of.take(of.len() as int) =~= of); }
        let (Some(input), Some(test)) = (input, test) else {
            return Json {
                at,
                kind: Is::Object(rest),
            };
        };
        proof! { lemma_inside(j, "input"@); }
        proof_decl! { let ghost (x, c) = (json(input), json(test)); }
        let input = self.renamed(input, inside, false);
        let Some((asked, excluded)) = self.parts(&test) else {
            return self.one_filter(input, test, rest, inside);
        };
        let mut outer: Vec<(String, Json)> = Vec::new();
        if let Some(at) = hull(&excluded) {
            outer.push(("at".to_owned(), at));
        }
        proof_decl! { let ghost (a, b) = (values(asked@), values(excluded@)); }
        let (one, other) = (over(asked), over(excluded));
        let inner = self.one_filter(input, one, rest, inside);
        proof_decl! { let ghost y = json(inner); }
        let r = self.one_filter(inner, other, outer, inside);
        proof! {
            let (e, d) = (get(y, "where"@)->0, get(json(r), "where"@)->0);
            lemma_gathers_said(json(one), e, a);
            lemma_gathers_said(json(other), d, b);
            assert(gathers(e, a) && gathers(d, b));
        }
        r
    }

    /// A filter of rows that are named already, with its test named and its own notes:
    /// one that is an exclusion's is not in the query (`from`).
    #[verus_spec(r =>
        requires
            beside_a_filter(rest@),
        ensures
            is_a(json(r), "filter"@),
            get(json(r), "input"@) == Some(json(input)),
            get(json(r), "where"@) matches Some(d) && same_said(json(test), d),
        decreases 0int, json(test), 2int,
    )]
    fn one_filter(&self, input: Json, test: Json, rest: Vec<(String, Json)>, inside: bool) -> Json {
        let mut of = None;
        let mut has_place = false;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= rest@.len(),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() {
            let place = if rest[i].0.as_str() == "at" {
                span(&rest[i].1)
            } else {
                None
            };
            if let Some((start, end)) = place {
                of = Some(self.owner(start, end));
                has_place = true;
            }
            i += 1;
        }
        // One without a place is where its test is.
        if !has_place && self.is_added(&test) {
            of = self.of(&test);
        }
        let named = Self::names(of.as_ref(), true, inside);
        let test = self.renamed(test, inside, true);
        let mut all: Vec<(String, Json)> = Vec::new();
        all.push(("node".to_owned(), text("filter")));
        all.push(("input".to_owned(), input));
        all.push(("where".to_owned(), test));
        proof_decl! { let ghost three = all@; }
        proof! { assert(all@.skip(3) =~= Seq::empty()); }
        let (mut has_via, mut has_from) = (false, false);
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == rest@,
                beside_a_filter(rest@),
                three.len() == 3,
                all@.len() >= 3,
                all@.take(3) == three,
                beside_a_filter(all@.skip(3)),
        ))]
        for (name, one) in rest {
            proof_decl! { let ghost was = all@; }
            proof! { assert(rest@[iter.index() as int].0 == name); }
            has_via = has_via || name.as_str() == "via";
            has_from = has_from || name.as_str() == "from";
            if let Some(member) = self.note(name, one, of.as_ref(), &named, inside) {
                all.push(member);
                proof! {
                    assert(all@.take(3) =~= was.take(3));
                    assert(all@.skip(3) =~= was.skip(3).push(member));
                }
            }
        }
        proof! { letters(); }
        if !named.is_empty() && !has_from {
            proof_decl! { let ghost was = all@; }
            let from = ("from".to_owned(), text("rule"));
            all.push(from);
            proof! {
                assert(all@.take(3) =~= was.take(3));
                assert(all@.skip(3) =~= was.skip(3).push(from));
            }
        }
        if let Some(via) = self.via(&named, has_via) {
            proof_decl! { let ghost was = all@; }
            all.push(via);
            proof! {
                assert(all@.take(3) =~= was.take(3));
                assert(all@.skip(3) =~= was.skip(3).push(via));
            }
        }
        proof! {
            assert(all@[0] == three[0] && all@[1] == three[1] && all@[2] == three[2]) by {
                assert(all@.take(3)[0] == all@[0] && all@.take(3)[1] == all@[1] && all@.take(3)[2] == all@[2]);
            }
            lemma_filter_keys(all@);
        }
        let r = Json {
            at: 0,
            kind: Is::Object(all),
        };
        proof! { lemma_json(r); }
        r
    }

    /// A member of a part that is of `of`, where it is a note: its place in the author's
    /// query, none for a part of an exclusion, or its `via` with `named` first. Any other
    /// member stays.
    #[verus_spec(r =>
        ensures
            r matches Some(it) ==> it.0@ == name@,
    )]
    fn note(
        &self,
        name: String,
        one: Json,
        of: Option<&Of>,
        named: &[usize],
        inside: bool,
    ) -> Option<(String, Json)> {
        if name.as_str() == "via" {
            return Some((name, self.steps(one, named, inside)));
        }
        if name.as_str() == "at" {
            return match of {
                None => Some((name, one)),
                Some(Of::Query(start, end)) => Some((name, spanned(*start, *end))),
                Some(_) => None,
            };
        }
        Some((name, one))
    }

    /// The `via` of a part that had none (`has_via`), which these exclusions are.
    #[verus_spec(r =>
        ensures
            r matches Some(it) ==> it.0@ == "via"@,
    )]
    fn via(&self, named: &[usize], has_via: bool) -> Option<(String, Json)> {
        if has_via {
            return None;
        }
        let steps = self.put_first(Vec::new(), named);
        if steps.is_empty() {
            None
        } else {
            Some(("via".to_owned(), list(steps)))
        }
    }

    /// The expansions of a part, after the exclusions that name it: a name that an
    /// exclusion calls comes after the exclusion's own.
    #[verus_spec(r =>
        ensures
            json(via) matches formal::Json::List(before) ==> (json(r) matches formal::Json::List(after) && after.len() >= before.len()),
    )]
    fn steps(&self, via: Json, named: &[usize], inside: bool) -> Json {
        proof! { lemma_json(via); }
        let at = via.at;
        let steps = match via.kind {
            Is::List(steps) => steps,
            kind => return Json { at, kind },
        };
        let mut callers: Vec<usize> = Vec::new();
        let mut all: Vec<Json> = Vec::with_capacity(steps.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == steps@,
                all@.len() == iter.index(),
        ))]
        for step in steps {
            let of = self.of(&step);
            let at = step.at;
            let members = match step.kind {
                Is::Object(members) => members,
                kind => {
                    all.push(Json { at, kind });
                    continue;
                }
            };
            let mut kept: Vec<(String, Json)> = Vec::with_capacity(members.len());
            for (name, one) in members {
                if name.as_str() != "at" {
                    kept.push((name, one));
                    continue;
                }
                match &of {
                    None => kept.push((name, one)),
                    Some(Of::Query(start, end)) => kept.push((name, spanned(*start, *end))),
                    Some(_) => {}
                }
            }
            all.push(Json {
                at,
                kind: Is::Object(kept),
            });
            if let Some(entries) = of.and_then(Of::entries) {
                for n in entries {
                    if !has(&callers, n) {
                        callers.push(n);
                    }
                }
            }
        }
        if !inside {
            all = self.put_first(all, &callers);
        }
        list(self.put_first(all, named))
    }

    /// Some expansions with these exclusions before them, but for those that are there.
    #[verus_spec(r =>
        ensures
            r@.len() >= steps@.len(),
            r@.skip(r@.len() - steps@.len()) == steps@,
    )]
    fn put_first(&self, mut steps: Vec<Json>, of: &[usize]) -> Vec<Json> {
        let mut all: Vec<Json> = Vec::with_capacity(steps.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let n = of[i];
            i += 1;
            if n >= self.entries.len() {
                continue;
            }
            let entry = &self.entries[n];
            let mut name = "exclusion::".to_owned();
            name.push_str(&entry.name);
            if !is_named(&steps, &name) {
                all.push(object(vec![
                    ("name", text(&name)),
                    ("definition", text(&entry.home)),
                ]));
            }
        }
        proof_decl! { let ghost (new, old) = (all@, steps@); }
        all.append(&mut steps);
        proof! { assert(all@.skip(new.len() as int) =~= old); }
        all
    }

    /// The plans of a module by their names, each with its exclusions named.
    #[verus_spec(r =>
        ensures
            plans_say(json(plans), json(r)),
    )]
    fn plans(&self, plans: Json) -> Json {
        proof! { lemma_json(plans); }
        let at = plans.at;
        let members = match plans.kind {
            Is::Object(members) => members,
            kind => return Json { at, kind },
        };
        let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == members@,
                all@.len() == iter.index(),
                forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k]).0@ == members@[k].0@
                    && related(json(members@[k].1), json(all@[k].1)),
        ))]
        for (name, plan) in members {
            all.push((name, self.renamed(plan, false, false)));
        }
        let r = Json {
            at,
            kind: Is::Object(all),
        };
        proof! {
            lemma_json(r);
            let (x, y) = (members_of(members@), members_of(all@));
            assert forall|k: int| 0 <= k < x.len() implies (#[trigger] x[k]).0 == y[k].0 && related(x[k].1, y[k].1) by {
                assert(all@[k].0@ == members@[k].0@);
            }
        }
        r
    }

    /// A whole module with its exclusions named.
    #[verus_spec(r =>
        ensures
            plans_related(json(module), json(r)),
            rest_stays(json(module), json(r)),
    )]
    pub(super) fn module(&self, module: Json) -> Json {
        proof! { lemma_json(module); }
        let at = module.at;
        let members = match module.kind {
            Is::Object(members) => members,
            kind => return Json { at, kind },
        };
        let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
        proof_decl! { let ghost of = members_of(members@); }
        proof! {
            assert(of.take(0) =~= Seq::empty());
            assert(members_of(all@) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == members@,
                of == members_of(members@),
                plans_related(formal::Json::Object(of.take(iter.index() as int)), formal::Json::Object(members_of(all@))),
                rest_stays(formal::Json::Object(of.take(iter.index() as int)), formal::Json::Object(members_of(all@))),
        ))]
        for (name, one) in members {
            proof_decl! { let ghost was = all@; }
            proof! {
                lemma_more(of, iter.index() as int);
                assert(of[iter.index() as int] == (name@, json(one)));
            }
            let one = if name.as_str() == "plans" {
                self.plans(one)
            } else if is_to_stay(&name) {
                one
            } else {
                self.renamed(one, false, true)
            };
            all.push((name, one));
            proof! {
                let now = members_of(all@);
                assert(now =~= members_of(was).push((name@, json(one))));
                assert(now.drop_last() =~= members_of(was));
            }
        }
        proof! { assert(of.take(of.len() as int) =~= of); }
        let r = Json {
            at,
            kind: Is::Object(all),
        };
        proof! { lemma_json(r); }
        r
    }
}

/// Whether a module's member of this name has no place and names no exclusion.
#[verus_spec(r => ensures r == stays(name@))]
fn is_to_stay(name: &str) -> bool {
    name == "language"
        || name == "profile"
        || name == "once"
        || name == "tokenizers"
        || name == "context"
}

/// Whether what is under this key has names for its keys, or is data: `at` is no place
/// there.
#[verus_spec(r => ensures r == is_kept(name@))]
fn is_name_or_data(name: &str) -> bool {
    name == "plans"
        || name == "tokenizers"
        || name == "names"
        || name == "const"
        || name == "example"
        || name == "empty"
}

/// Whether a part has this text under a key.
#[verus_spec(r => ensures r == (get(json(*part), key@) == Some(formal::Json::Str(text@))))]
fn is_under(part: &Json, key: &str, text: &str) -> bool {
    match under(part, key) {
        Some(of) => match &of.kind {
            Is::Str(is) => is.as_str() == text,
            _ => false,
        },
        None => false,
    }
}

/// Whether a part is a node of this kind.
#[verus_spec(r => ensures r == is_a(json(*part), kind@))]
fn is_node(part: &Json, kind: &str) -> bool {
    is_under(part, "node", kind)
}

/// The place of a part.
#[verus_spec(r =>
    ensures
        r matches Some((start, end)) ==> stands(json(*part), start, end) && start <= i64::MAX && end <= i64::MAX,
        r is None ==> is_nowhere(*part),
)]
fn place_of(part: &Json) -> Option<(usize, usize)> {
    span(under(part, "at")?)
}

/// Whether one of some expansions has this name.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < steps@.len() && get(json(#[trigger] steps@[i]), "name"@) == Some(formal::Json::Str(name@)),
)]
fn is_named(steps: &[Json], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            forall|k: int| 0 <= k < i ==> get(json(#[trigger] steps@[k]), "name"@) != Some(formal::Json::Str(name@)),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        if is_under(&steps[i], "name", name) {
            return true;
        }
        i += 1;
    }
    false
}

/// A place, when that is what this is.
#[verus_spec(r =>
    ensures
        r matches Some((start, end)) ==> json(*at) == place_json(start, end) && start <= i64::MAX && end <= i64::MAX,
        r is None ==> has_huge(*at) || forall|start: usize, end: usize| json(*at) != #[trigger] place_json(start, end),
)]
fn span(at: &Json) -> Option<(usize, usize)> {
    proof! {
        lemma_json(*at);
        assert forall|start: usize, end: usize| json(*at) == #[trigger] place_json(start, end) implies json(*at)
            is List && json(*at)->List_0.len() == 2 && json(*at)->List_0[0] == formal::Json::Int(start as int) && json(*at)->List_0[1]
            == formal::Json::Int(end as int) by {}
    }
    let Is::List(ends) = &at.kind else {
        return None;
    };
    proof! { assert(json(*at)->List_0.len() == ends@.len()); }
    if ends.len() != 2 {
        return None;
    }
    proof! {
        lemma_json(ends@[0]);
        lemma_json(ends@[1]);
        assert(json(*at)->List_0[0] == json(ends@[0]));
        assert(json(*at)->List_0[1] == json(ends@[1]));
    }
    let Is::Int(start) = &ends[0].kind else {
        proof! { assert(ends@[0].kind is Huge || !(json(ends@[0]) is Int)); }
        return None;
    };
    let Is::Int(end) = &ends[1].kind else {
        proof! { assert(ends@[1].kind is Huge || !(json(ends@[1]) is Int)); }
        return None;
    };
    let (Ok(start), Ok(end)) = (usize::try_from(*start), usize::try_from(*end)) else {
        return None;
    };
    proof! {
        assert(json(*at)->List_0 =~= seq![formal::Json::Int(start as int), formal::Json::Int(end as int)]);
    }
    Some((start, end))
}

/// A place as a module writes it.
#[verus_spec(r =>
    ensures
        start <= i64::MAX && end <= i64::MAX ==> json(r) == place_json(start, end),
)]
fn spanned(start: usize, end: usize) -> Json {
    let (first, last) = (edge(start), edge(end));
    let r = list(vec![int(first), int(last)]);
    proof! {
        if start <= i64::MAX && end <= i64::MAX {
            assert(json(r)->List_0 =~= seq![formal::Json::Int(start as int), formal::Json::Int(end as int)]);
        }
    }
    r
}

/// An end of a place, as a number of the module's.
#[verus_spec(r => ensures at <= i64::MAX ==> r == at)]
fn edge(at: usize) -> i64 {
    i64::try_from(at).unwrap_or(i64::MAX)
}

/// From where the first of some parts starts to where the last one ends, where any of them
/// has a place.
#[verus_spec(r =>
    ensures
        match r {
            None => forall|i: int| 0 <= i < parts@.len() ==> #[trigger] is_nowhere(parts@[i]),
            Some(whole) => exists|start: usize, end: usize| json(whole) == #[trigger] place_json(start, end) && bounds(parts@, start, end),
        },
)]
fn hull(parts: &[Json]) -> Option<Json> {
    let mut whole: Option<(usize, usize)> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            match whole {
                None => forall|k: int| 0 <= k < i ==> #[trigger] is_nowhere(parts@[k]),
                Some((first, last)) => first <= i64::MAX && last <= i64::MAX && bounds(parts@.take(i as int), first, last),
            },
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        proof_decl! { let ghost was = whole; }
        if let Some((start, end)) = place_of(&parts[i]) {
            proof! { lemma_bounds(parts@, i as int, was, start, end); }
            whole = match whole {
                None => Some((start, end)),
                Some((first, last)) => Some((
                    if start < first { start } else { first },
                    if end > last { end } else { last },
                )),
            };
        }
        proof! {
            if let Some((first, last)) = whole {
                if is_nowhere(parts@[i as int]) && whole == was {
                    lemma_bounds_none(parts@, i as int, first, last);
                }
            }
        }
        i += 1;
    }
    proof! { assert(parts@.take(i as int) =~= parts@); }
    let (start, end) = whole?;
    Some(spanned(start, end))
}

/// A test that asks all of some.
#[verus_spec(r =>
    requires
        tests@.len() > 0,
    ensures
        gathers(json(r), values(tests@)),
)]
fn over(mut tests: Vec<Json>) -> Json {
    proof_decl! { let ghost of = values(tests@); }
    if tests.len() == 1 {
        return tests.remove(0);
    }
    let at = hull(&tests);
    let mut all = vec![("all", list(tests))];
    if let Some(at) = at {
        all.push(("at", at));
    }
    let r = object(all);
    proof! {
        letters();
        let members = json(r)->Object_0;
        lemma_under(members, "all"@, 0);
        assert(get(json(r), "all"@) == Some(formal::Json::List(of)));
    }
    r
}

/// Whether a test may fail the run or drop the row by itself: it has a box
/// that may fail in a way other than to give nothing, or an option that says so
/// (`on_fail: error`, `past: fail`, `past: off`), alone or as one that an open value may have.
// unproved(pending #5662): that a test it lets through stops nothing; of a language of
// expressions `comes_apart` says that, and a proof rests on it alone
#[verus_spec(decreases json(*part))]
fn may_stop(part: &Json) -> bool {
    proof! { lemma_json(*part); }
    match &part.kind {
        Is::Str(option) => stops(option),
        Is::List(all) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    json(*part) == listed(all@),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                proof! { assert(json(*part)->List_0[i as int] == json(all@[i as int])); }
                if may_stop(&all[i]) {
                    return true;
                }
                i += 1;
            }
            false
        }
        Is::Object(members) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= members@.len(),
                    json(*part) == formal::Json::Object(members_of(members@)),
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                let (name, of) = (members[i].0.as_str(), &members[i].1);
                proof! { assert(json(*part)->Object_0[i as int].1 == json(members@[i as int].1)); }
                i += 1;
                if name == "box" {
                    if under(part, "on_failure").is_none() {
                        return true;
                    }
                } else if name == "on_fail" || name == "past" {
                    if is_under(of, "open", "any") || may_stop(of) {
                        return true;
                    }
                } else if !is_name_or_data(name) && !is_words(name) && may_stop(of) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Whether an option stops the run or the row.
#[verus_spec(r =>
    ensures
        r == (option@ == "error"@ || option@ == "fail"@ || option@ == "drop"@ || option@ == "off"@),
)]
fn stops(option: &str) -> bool {
    option == "error" || option == "fail" || option == "drop" || option == "off"
}

/// Whether what is under this key is a name or a text of the query, and no option.
#[verus_spec(r =>
    ensures
        r == (name@ == "field"@ || name@ == "param"@ || name@ == "name"@ || name@ == "written"@
            || name@ == "reason"@ || name@ == "id"@ || name@ == "via"@),
)]
fn is_words(name: &str) -> bool {
    name == "field"
        || name == "param"
        || name == "name"
        || name == "written"
        || name == "reason"
        || name == "id"
        || name == "via"
}
