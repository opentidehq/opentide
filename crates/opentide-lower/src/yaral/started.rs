//! What a lowering has before the lines of `events` are read: its inputs and the names of the query.
//!
//! What is proved: `Lowering::scan` makes one input of each variable, table and bare field that the
//! sections of a query read, no two of one name ([`are_found`]), where nothing stands behind its
//! `condition` and it has no option; [`names_first`] and [`groups_first`] are what
//! `Lowering::named_first` leaves of a lowering and what `Lowering::grouped_first` makes of `match`:
//! a key for each name that it lists, worth what the meaning says of it ([`keys_told`]), with no
//! variable left out ([`names_told`]).
//! The lowering then reads each variable of `outcome` and of `match` by its name on the rows of the
//! groups ([`lemma_names_read`]).
//! Where `condition` asks for an event of each variable ([`asks_each`]) the lowering takes none for
//! one that may be absent ([`lemma_none_absent`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Line, Part, Path, Query, Says, WindowKind as Windows};
use vstd::prelude::*;
use vstd::std_specs::btree::btree_set_inv;

use super::clauses::{lowers_window, timed_unsplit};
use super::exists::{line_needs, needing, needs, stands_on};
use super::expr::covered;
use super::fields::{Input, Source};
use super::fits::{grows, input_from, input_of, proved_in, result_column, widens};
use super::given::{gives_field, says_side};
use super::group_row::comes_before;
use super::joins::{all_there, events_sized, pivot_of};
use super::joint::named_apart;
use super::keyed::{keys_covered, names_part, names_parts};
use super::lines::assigned;
use super::linked::{Chained, inputs_at};
use super::marked::{absent_found, lemma_line_marked};
use super::meaning::stages::groups::window_of;
use super::meaning::stages::reads::match_by;
use super::named::lemma_at_some;
use super::ordinary::{
    Made as Lines, compared, finds_inputs, lemma_events_made, made_right, ordinary_lines,
};
use super::page::terms_worth;
use super::parts::{children, lemma_preorder, preorder, preorders};
use super::plans::ends_there;
use super::query::{Read, Rest, Root0, WindowKind, are_sorted, is_read, of_part, read_by};
use super::shows::terms_of;
use super::sourced::{inputs_sourced, sources_plain};
use super::spelled::written_of_path;
use super::stood::{
    assigns, defined, defines, is_joined, is_line, is_test, line_at, one_each, plain_lines,
};
use super::tied::starts_right;
use super::whole::joins_plainly;
use super::{Ctx, Lowering};
use crate::form::Term;

verus! {

// ---- What is read
/// The expression a line says: of a `left join`, what it joins on.
pub(super) open spec fn said_by(line: Line) -> Option<Part> {
    match line.says {
        Says::Part(part) => Some(part),
        Says::Outer(Some(part)) => Some(part),
        _ => None,
    }
}

/// Whether a part is a field of a variable, or a column of a table by that name.
pub(super) open spec fn is_of(part: Part, v: Text) -> bool {
    match part.is {
        Kind::Field(path) => path.of@ == v,
        Kind::Column(table, _) => "%"@ + table@ == v,
        _ => false,
    }
}

/// Whether one of the first `n` of some parts is.
pub(super) open spec fn one_names(parts: Seq<Part>, n: int, v: Text) -> bool {
    exists|k: int| 0 <= k < n && is_of(#[trigger] parts[k], v)
}

/// Whether a part reads a variable or a table, itself or in a part of it.
pub(super) open spec fn reads_name(part: Part, v: Text) -> bool {
    one_names(preorder(part), preorder(part).len() as int, v)
}

/// The same of the first `n` of some parts.
pub(super) open spec fn parts_name(parts: Seq<Part>, n: int, v: Text) -> bool {
    exists|k: int| 0 <= k < n && reads_name(#[trigger] parts[k], v)
}

/// The same of the first `n` of some lines.
pub(super) open spec fn lines_name(lines: Seq<Line>, n: int, v: Text) -> bool {
    exists|k: int|
        0 <= k < n && (said_by(#[trigger] lines[k]) matches Some(part) && reads_name(part, v))
}

/// Whether one of the first `n` names is this one.
pub(super) open spec fn names_one(names: Seq<String>, n: int, v: Text) -> bool {
    exists|k: int| 0 <= k < n && (#[trigger] names[k])@ == v
}

/// Whether one of the first `n` lines is a `cross join` of a variable.
pub(super) open spec fn lines_cross(lines: Seq<Line>, n: int, v: Text) -> bool {
    exists|k: int|
        0 <= k < n && ((#[trigger] lines[k]).says matches Says::Cross(names) && names_one(
            names@,
            names@.len() as int,
            v,
        ))
}

/// Whether one of the first `n` of `match` groups by a field of a variable.
pub(super) open spec fn match_names_one(query: Query, n: int, v: Text) -> bool {
    exists|k: int|
        0 <= k < n && parts_name(
            (#[trigger] query.matched@[k]).by@,
            query.matched@[k].by@.len() as int,
            v,
        )
}

/// Whether `match` of a query lists a placeholder.
pub(super) open spec fn in_match(query: Query, y: Text) -> bool {
    exists|i: int|
        0 <= i < match_by(query).len() && ((#[trigger] match_by(
            query,
        )[i]).is matches Kind::Variable(x) && x@ == y)
}

/// Whether `match` of a query lists a field that the groups may have under this name.
pub(super) open spec fn names_field(query: Query, v: Text) -> bool {
    exists|i: int|
        0 <= i < match_by(query).len() && (#[trigger] match_by(query)[i]).is is Field && may_name(
            match_by(query)[i],
            v,
        )
}

/// Whether the names that a lowering has for `outcome` are those that its lines assign.
pub(super) open spec fn outcomes_said(l: Lowering, query: Query) -> bool {
    &&& forall|v: Text| #[trigger] l.outcomes.has(v) ==> lines_assign(query.outcome@, v)
    &&& forall|v: Text, k: int|
        0 <= k < query.outcome@.len() && #[trigger] gives_name(query.outcome@[k], v)
            ==> l.outcomes.has(v)
}

/// What the lowering groups by is what `match` lists: each placeholder of it, and what else under
/// the name of one of its fields.
pub(super) open spec fn keys_said(l: Lowering, query: Query) -> bool {
    &&& forall|v: Text| #[trigger] in_match(query, v) ==> l.keys.has(v)
    &&& forall|v: Text| #[trigger] l.keys.has(v) ==> in_match(query, v) || names_field(query, v)
}

/// Whether a query reads a variable or a table in `events`, `match`, `outcome` or `condition`.
pub(super) open spec fn names_input(query: Query, v: Text) -> bool {
    ||| lines_name(query.events@, query.events@.len() as int, v)
    ||| lines_name(query.outcome@, query.outcome@.len() as int, v)
    ||| lines_name(query.condition@, query.condition@.len() as int, v)
    ||| match_names_one(query, query.matched@.len() as int, v)
    ||| lines_cross(query.events@, query.events@.len() as int, v)
}

/// Whether no section behind `condition` reads anything.
pub(super) open spec fn nothing_later(query: Query) -> bool {
    query.dedup@.len() == 0 && query.select@.len() == 0 && query.order@.len() == 0
}

// ---- What is found
/// Whether a name was found.
pub(super) open spec fn is_found(found: Seq<(String, Option<Root0>)>, v: Text) -> bool {
    exists|k: int| 0 <= k < found.len() && (#[trigger] found[k]).0@ == v
}

pub(super) proof fn lemma_one_found(
    had: Seq<(String, Option<Root0>)>,
    now: Seq<(String, Option<Root0>)>,
)
    requires
        now.len() == had.len() + 1,
        now.drop_last() == had,
    ensures
        forall|v: Text| #[trigger] is_found(now, v) == (is_found(had, v) || now.last().0@ == v),
{
    assert forall|k: int| 0 <= k < had.len() implies #[trigger] had[k] == now[k] by {
        assert(now.drop_last()[k] == now[k]);
    }
    assert forall|v: Text| #[trigger]
        is_found(now, v) == (is_found(had, v) || now.last().0@ == v) by {
        if is_found(had, v) {
            let k = choose|k: int| 0 <= k < had.len() && (#[trigger] had[k]).0@ == v;
            assert(now[k].0@ == v);
        }
        if is_found(now, v) {
            let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k]).0@ == v;
            if k < had.len() {
                assert(had[k].0@ == v);
            }
        }
        if now.last().0@ == v {
            assert(now[now.len() - 1].0@ == v);
        }
    }
}

pub(super) proof fn lemma_one_named(parts: Seq<Part>, n: int)
    requires
        0 <= n < parts.len(),
    ensures
        forall|v: Text| #[trigger]
            one_names(parts, n + 1, v) == (one_names(parts, n, v) || is_of(parts[n], v)),
{
    assert forall|v: Text| #[trigger]
        one_names(parts, n + 1, v) == (one_names(parts, n, v) || is_of(parts[n], v)) by {
        if one_names(parts, n, v) {
            let k = choose|k: int| 0 <= k < n && is_of(#[trigger] parts[k], v);
            assert(is_of(parts[k], v));
        }
        if one_names(parts, n + 1, v) {
            let k = choose|k: int| 0 <= k < n + 1 && is_of(#[trigger] parts[k], v);
            assert(k < n || k == n);
        }
    }
}

/// Whether some names with their sources are all different.
pub(super) open spec fn all_differ(names: Seq<(String, Source)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < names.len() ==> (#[trigger] names[i]).0@ != (#[trigger] names[j]).0@
}

/// Whether a name is one of them.
pub(super) open spec fn is_sourced(names: Seq<(String, Source)>, v: Text) -> bool {
    exists|k: int| 0 <= k < names.len() && (#[trigger] names[k]).0@ == v
}

/// The same names with other sources.
pub(super) proof fn lemma_same_sourced(had: Seq<(String, Source)>, now: Seq<(String, Source)>)
    requires
        had.len() == now.len(),
        forall|k: int| 0 <= k < had.len() ==> (#[trigger] now[k]).0@ == had[k].0@,
    ensures
        forall|v: Text| #[trigger] is_sourced(now, v) == is_sourced(had, v),
        all_differ(had) ==> all_differ(now),
{
    assert forall|v: Text| #[trigger] is_sourced(now, v) == is_sourced(had, v) by {
        if is_sourced(had, v) {
            let k = choose|k: int| 0 <= k < had.len() && (#[trigger] had[k]).0@ == v;
            assert(now[k].0@ == v);
        }
        if is_sourced(now, v) {
            let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k]).0@ == v;
            assert(had[k].0@ == v);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < now.len() && all_differ(had) implies (
    #[trigger] now[i]).0@ != (#[trigger] now[j]).0@ by {
        assert(had[i].0@ != had[j].0@);
    }
}

pub(super) proof fn lemma_one_sourced(had: Seq<(String, Source)>, one: (String, Source))
    ensures
        forall|v: Text| #[trigger]
            is_sourced(had.push(one), v) == (is_sourced(had, v) || one.0@ == v),
        all_differ(had) && !is_sourced(had, one.0@) ==> all_differ(had.push(one)),
{
    let now = had.push(one);
    assert(now[had.len() as int] == one);
    assert forall|v: Text| #[trigger] is_sourced(now, v) == (is_sourced(had, v) || one.0@ == v) by {
        if is_sourced(had, v) {
            let k = choose|k: int| 0 <= k < had.len() && (#[trigger] had[k]).0@ == v;
            assert(now[k].0@ == v);
        }
        if is_sourced(now, v) {
            let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k]).0@ == v;
            if k < had.len() {
                assert(had[k].0@ == v);
            }
        }
    }
    assert forall|i: int, j: int|
        0 <= i < j < now.len() && all_differ(had) && !is_sourced(had, one.0@) implies (
    #[trigger] now[i]).0@ != (#[trigger] now[j]).0@ by {
        assert(had[i] == now[i]);
        if j < had.len() {
            assert(had[j] == now[j]);
        }
    }
}

// ---- The inputs
/// Whether the input of a source comes before what the events are joined with.
pub(super) open spec fn comes_first(source: Source) -> bool {
    source is Events || source is Detections || source is Stage
}

/// Whether the input of a name is made by now: those of events come first, and of the kind at
/// work the first `n` are there.
pub(super) open spec fn is_taken(
    names: Seq<(String, Source)>,
    events: bool,
    n: int,
    k: int,
) -> bool {
    0 <= k < names.len() && if comes_first(names[k].1) == events {
        k < n
    } else {
        !events
    }
}

/// What the columns of a variable are named by above a join.
pub(super) open spec fn shown_as(v: Text) -> Text {
    if v.len() == 0 {
        "events"@
    } else {
        v
    }
}

/// Whether each input shows what its variable does and no two have one variable.
pub(super) open spec fn inputs_differ(inputs: Seq<Input>) -> bool {
    &&& forall|i: int|
        0 <= i < inputs.len() ==> (#[trigger] inputs[i]).shown@ == shown_as(inputs[i].var@)
    &&& forall|i: int, j: int|
        0 <= i < j < inputs.len() ==> (#[trigger] inputs[i]).var@ != (#[trigger] inputs[j]).var@
}

/// Whether a variable has an input.
pub(super) open spec fn has_var(inputs: Seq<Input>, v: Text) -> bool {
    exists|i: int| 0 <= i < inputs.len() && (#[trigger] inputs[i]).var@ == v
}

/// Whether a variable is a name that is taken.
pub(super) open spec fn is_from(
    names: Seq<(String, Source)>,
    events: bool,
    n: int,
    v: Text,
) -> bool {
    exists|k: int| #[trigger] is_taken(names, events, n, k) && names[k].0@ == v
}

/// Whether the inputs are those of the names that are taken.
pub(super) open spec fn are_added(
    inputs: Seq<Input>,
    names: Seq<(String, Source)>,
    events: bool,
    n: int,
) -> bool {
    &&& inputs_differ(inputs)
    &&& forall|i: int|
        0 <= i < inputs.len() ==> is_from(names, events, n, (#[trigger] inputs[i]).var@)
    &&& forall|k: int| #[trigger] is_taken(names, events, n, k) ==> has_var(inputs, names[k].0@)
}

/// One name more: an input is made of it where it is of the kind at work.
pub(super) proof fn lemma_one_added(
    had: Seq<Input>,
    now: Seq<Input>,
    names: Seq<(String, Source)>,
    events: bool,
    n: int,
)
    requires
        all_differ(names),
        are_added(had, names, events, n),
        0 <= n < names.len(),
        if comes_first(names[n].1) == events {
            now.len() == had.len() + 1 && now.drop_last() == had && now.last().var@ == names[n].0@
                && now.last().shown@ == shown_as(names[n].0@)
        } else {
            now == had
        },
    ensures
        are_added(now, names, events, n + 1),
{
    let more = comes_first(names[n].1) == events;
    assert forall|k: int| #[trigger]
        is_taken(names, events, n + 1, k) == (is_taken(names, events, n, k) || (more && k
            == n)) by {}
    if more {
        assert forall|i: int| 0 <= i < had.len() implies #[trigger] now[i] == had[i] by {
            assert(now.drop_last()[i] == now[i]);
        }
        let end = had.len() as int;
        assert(now[end] == now.last());
        assert forall|i: int| 0 <= i < now.len() implies is_from(
            names,
            events,
            n + 1,
            (#[trigger] now[i]).var@,
        ) by {
            if i < end {
                let k = choose|k: int| #[trigger]
                    is_taken(names, events, n, k) && names[k].0@ == had[i].var@;
                assert(is_taken(names, events, n + 1, k));
            } else {
                assert(is_taken(names, events, n + 1, n));
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < now.len() implies (#[trigger] now[i]).var@ != (
        #[trigger] now[j]).var@ by {
            assert(now[i] == had[i]);
            if j < end {
                assert(now[j] == had[j]);
            } else {
                let k = choose|k: int| #[trigger]
                    is_taken(names, events, n, k) && names[k].0@ == had[i].var@;
                assert(k != n);
                if k < n {
                    assert(names[k].0@ != names[n].0@);
                } else {
                    assert(names[n].0@ != names[k].0@);
                }
            }
        }
        assert forall|k: int| #[trigger] is_taken(names, events, n + 1, k) implies has_var(
            now,
            names[k].0@,
        ) by {
            if k == n {
                assert(now[end].var@ == names[k].0@);
            } else {
                assert(is_taken(names, events, n, k));
                let i = choose|i: int|
                    0 <= i < had.len() && (#[trigger] had[i]).var@ == names[k].0@;
                assert(now[i].var@ == names[k].0@);
            }
        }
    } else {
        assert forall|i: int| 0 <= i < now.len() implies is_from(
            names,
            events,
            n + 1,
            (#[trigger] now[i]).var@,
        ) by {
            let k = choose|k: int| #[trigger]
                is_taken(names, events, n, k) && names[k].0@ == had[i].var@;
            assert(is_taken(names, events, n + 1, k));
        }
    }
}

/// Once all events are there, what they are joined with comes.
pub(super) proof fn lemma_all_events(inputs: Seq<Input>, names: Seq<(String, Source)>)
    requires
        are_added(inputs, names, true, names.len() as int),
    ensures
        are_added(inputs, names, false, 0),
{
    let n = names.len() as int;
    assert forall|k: int| #[trigger]
        is_taken(names, false, 0, k) == is_taken(names, true, n, k) by {}
    assert forall|i: int| 0 <= i < inputs.len() implies is_from(
        names,
        false,
        0,
        (#[trigger] inputs[i]).var@,
    ) by {
        let k = choose|k: int| #[trigger]
            is_taken(names, true, n, k) && names[k].0@ == inputs[i].var@;
        assert(is_taken(names, false, 0, k));
    }
    assert forall|k: int| #[trigger] is_taken(names, false, 0, k) implies has_var(
        inputs,
        names[k].0@,
    ) by {
        assert(is_taken(names, true, n, k));
    }
}

/// Whether the inputs are those that a query reads, or the one without a variable where it reads
/// none.
pub(super) open spec fn are_found(inputs: Seq<Input>, query: Query) -> bool {
    &&& inputs.len() > 0
    &&& inputs_differ(inputs)
    &&& forall|v: Text| #[trigger] names_input(query, v) ==> has_var(inputs, v)
    &&& forall|i: int, v: Text|
        0 <= i < inputs.len() && #[trigger] names_input(query, v) ==> names_input(
            query,
            (#[trigger] inputs[i]).var@,
        )
    &&& inputs.len() > 1 ==> forall|i: int|
        0 <= i < inputs.len() ==> names_input(query, (#[trigger] inputs[i]).var@)
}

/// All names have their input.
pub(super) proof fn lemma_are_found(
    had: Seq<Input>,
    inputs: Seq<Input>,
    names: Seq<(String, Source)>,
    query: Query,
)
    requires
        are_added(had, names, false, names.len() as int),
        forall|v: Text| #[trigger] names_input(query, v) == is_sourced(names, v),
        if had.len() == 0 {
            inputs.len() == 1 && inputs[0].shown@ == shown_as(inputs[0].var@)
        } else {
            inputs == had
        },
    ensures
        are_found(inputs, query),
{
    let n = names.len() as int;
    assert forall|v: Text| #[trigger] names_input(query, v) implies has_var(had, v) by {
        assert(is_sourced(names, v));
        let k = choose|k: int| 0 <= k < names.len() && (#[trigger] names[k]).0@ == v;
        assert(is_taken(names, false, n, k));
    }
    assert forall|i: int, v: Text|
        0 <= i < inputs.len() && #[trigger] names_input(query, v) implies names_input(
        query,
        (#[trigger] inputs[i]).var@,
    ) by {
        assert(has_var(had, v));
        let k = choose|k: int| #[trigger]
            is_taken(names, false, n, k) && names[k].0@ == had[i].var@;
        assert(is_sourced(names, had[i].var@));
    }
    assert forall|i: int| 0 <= i < inputs.len() && inputs.len() > 1 implies names_input(
        query,
        (#[trigger] inputs[i]).var@,
    ) by {
        let k = choose|k: int| #[trigger]
            is_taken(names, false, n, k) && names[k].0@ == had[i].var@;
        assert(is_sourced(names, had[i].var@));
    }
}

// ---- The names
/// Whether a line assigns a variable.
pub(super) open spec fn line_assigns(line: Line, v: Text) -> bool {
    line.says matches Says::Part(part) && part.is matches Kind::Compare(a, _, _, _)
        && a.is matches Kind::Variable(x) && x@ == v
}

/// Whether a line of `outcome` gives a variable of this name its value.
pub(super) open spec fn gives_name(line: Line, v: Text) -> bool {
    assigned(line) matches Some((x, _)) && x == v
}

/// Whether a lowering reads on the rows of the groups, each by its own name, every variable that
/// `outcome` gives a value and every variable of `match`.
pub(super) open spec fn names_read(l: Lowering, query: Query) -> bool {
    &&& forall|k: int, v: Text|
        0 <= k < query.outcome@.len() && #[trigger] gives_name(query.outcome@[k], v)
            ==> result_column(l, v, Ctx::Grouped)
    &&& forall|k: int, v: Text|
        0 <= k < match_by(query).len() && #[trigger] is_named_by(match_by(query)[k], v)
            ==> result_column(l, v, Ctx::Grouped)
}

/// Whether one of some lines does.
pub(super) open spec fn lines_assign(lines: Seq<Line>, v: Text) -> bool {
    exists|i: int| 0 <= i < lines.len() && line_assigns(#[trigger] lines[i], v)
}

/// Whether what `match` lists has a name of its own.
pub(super) open spec fn has_part(query: Query, name: (String, Option<&Part>)) -> bool {
    exists|c: int, i: int|
        0 <= c < query.matched@.len() && 0 <= i < query.matched@[c].by@.len() && names_part(
            name,
            #[trigger] query.matched@[c].by@[i],
        )
}

/// The same, where the thing may be had under that name.
pub(super) open spec fn has_named(query: Query, name: (String, Option<&Part>)) -> bool {
    exists|c: int, i: int|
        0 <= c < query.matched@.len() && 0 <= i < query.matched@[c].by@.len() && names_part(
            name,
            #[trigger] query.matched@[c].by@[i],
        ) && may_name(query.matched@[c].by@[i], name.0@)
}

/// Whether the names are those of all that the one `match` of a query lists, each with what reads
/// it: in its order where it lists no name twice, and of each variable in any case.
pub(super) open spec fn names_told(query: Query, names: Seq<(String, Option<&Part>)>) -> bool {
    &&& query.matched@.len() == 1 && names.len() == query.matched@[0].by@.len() ==> names_parts(
        names,
        query.matched@[0].by@,
    )
    &&& forall|i: int, j: int|
        0 <= i < j < names.len() ==> (#[trigger] names[i]).0@ != (#[trigger] names[j]).0@
    &&& forall|c: int, i: int, v: Text|
        0 <= c < query.matched@.len() && 0 <= i < query.matched@[c].by@.len()
            && #[trigger] is_named_by(query.matched@[c].by@[i], v) ==> has_name(names, v)
}

/// Whether the groups may have a thing that `match` lists under this name: a variable under its
/// own, a field under its path or under its variable and its path.
pub(super) open spec fn may_name(part: Part, v: Text) -> bool {
    match part.is {
        Kind::Variable(x) => v == x@,
        Kind::Field(path) => v == written_of_path(path) || v == path.of@ + "."@ + written_of_path(
            path,
        ),
        _ => false,
    }
}

/// Whether the one `match` of a query lists variables and fields alone, no two of which may have
/// one name, as `$h` and `$e.principal.ip`. Of two things of one name the lowering keeps the first.
/// A field may be named by its path alone here, so this also refuses
/// `match: $h, $e1.principal.ip, $e2.principal.ip`, whose fields the lowering names apart.
pub(super) open spec fn names_apart(query: Query) -> bool {
    &&& query.matched@.len() == 1
    &&& forall|i: int|
        0 <= i < query.matched@[0].by@.len() ==> (
        #[trigger] query.matched@[0].by@[i]).is is Variable || query.matched@[0].by@[i].is is Field
    &&& forall|i: int, j: int, v: Text|
        0 <= i < j < query.matched@[0].by@.len() && #[trigger] may_name(query.matched@[0].by@[i], v)
            ==> !#[trigger] may_name(query.matched@[0].by@[j], v)
}

/// Whether a part is a variable of this name.
pub(super) open spec fn is_named_by(part: Part, v: Text) -> bool {
    part.is matches Kind::Variable(x) && x@ == v
}

/// Whether one of some names is this one.
pub(super) open spec fn has_name(names: Seq<(String, Option<&Part>)>, v: Text) -> bool {
    exists|k: int| 0 <= k < names.len() && (#[trigger] names[k]).0@ == v
}

/// What `Lowering::named_first` leaves of a lowering that has no input yet: the inputs are those
/// that the query reads, `names` are of things that `match` lists, and one at least where the
/// first that it lists is a variable; and but for these, for the names of `outcome` and for what
/// `match` groups by, it is the same. It says so of a query that reads nothing behind its
/// `condition` and has no `setup`.
pub(super) open spec fn names_first(
    before: Lowering,
    query: Query,
    after: Lowering,
    names: Seq<(String, Option<&Part>)>,
) -> bool {
    &&& forall|i: int| 0 <= i < names.len() ==> has_part(query, #[trigger] names[i])
    &&& names_told(query, names)
    &&& query.matched@.len() > 0 && query.matched@[0].by@.len() > 0
        && query.matched@[0].by@[0].is is Variable ==> names.len() > 0
    &&& before.inputs@.len() == 0 && nothing_later(query) && query.setup@.len() == 0 ==> {
        &&& after == (Lowering {
            inputs: after.inputs,
            outcomes: after.outcomes,
            matched: after.matched,
            keys: after.keys,
            ..before
        })
        &&& are_found(after.inputs@, query)
        &&& no_stages(before) && sources_plain(query) && query.matched@.len() <= 1
            ==> inputs_sourced(query, after.inputs@)
        &&& before.matched@.len() == 0 && names_apart(query) ==> names.len()
            == query.matched@[0].by@.len()
        &&& before.matched@.len() == 0 ==> forall|i: int|
            0 <= i < names.len() ==> has_named(query, #[trigger] names[i])
        &&& forall|v: Text| #[trigger]
            after.outcomes.has(v) ==> before.outcomes.has(v) || lines_assign(query.outcome@, v)
        &&& forall|k: int, v: Text|
            0 <= k < query.outcome@.len() && #[trigger] gives_name(query.outcome@[k], v)
                ==> after.outcomes.has(v)
        &&& forall|v: Text| #[trigger]
            after.keys.has(v) == (before.keys.has(v) || has_name(names, v))
    }
}

// ---- `match`
/// Whether `match` of a query says no window, or one that the lowering has.
pub(super) open spec fn window_kept(query: Query, rest: Rest) -> bool {
    query.matched@.len() > 0 && (query.matched@[0].window is None || rest.window is Some)
}

/// Whether some keys are those of the names that `match` lists: one for each, in their order and
/// under its name, and worth on each row what the meaning says that the thing is, where each name
/// has its value.
pub(super) open spec fn keys_told(
    before: Lowering,
    after: Lowering,
    names: Seq<(String, Option<&Part>)>,
    keys: Seq<(String, Term)>,
) -> bool {
    &&& keys.len() == names.len()
    &&& forall|i: int| 0 <= i < keys.len() ==> (#[trigger] keys[i]).0@ == names[i].0@
    &&& proved_in(before) && !before.rows && keys_covered(before, names) ==> forall|by: Seq<Part>|
     #[trigger]
        names_parts(names, by) ==> terms_worth(before, after, Ctx::Above, terms_of(keys), by, true)
}

/// What `Lowering::grouped_first` makes of `match`: a query with names to group by groups; its
/// window is before or after an event just where the query says so; its keys are those of the names
/// ([`keys_told`]), and behind them one more where a window is not lowered; and where each name
/// has its value, the lowering has only read more.
pub(super) open spec fn groups_first(
    before: Lowering,
    query: Query,
    after: Lowering,
    names: Seq<(String, Option<&Part>)>,
    rest: Rest,
    grouped: bool,
) -> bool {
    &&& names.len() > 0 && query.matched@.len() > 0 ==> grouped
    &&& after.rows == !grouped
    &&& rest.window matches Some(w) ==> query.matched@.len() > 0 && (
    query.matched@[0].window matches Some(asked) && asked.seconds == Some(w.seconds) && w.seconds
        > 0 && same_kind(w.kind, asked.kind))
    &&& lowers_window(query) && timed_unsplit(after) ==> rest.window is Some
    &&& query.matched@.len() == 0 ==> rest.keys@.len() == 0
    &&& window_kept(query, rest) ==> keys_told(
        before,
        Lowering { rows: before.rows, ..after },
        names,
        rest.keys@,
    )
    &&& query.matched@.len() > 0 && !window_kept(query, rest) ==> rest.keys@.len() == names.len()
        + 1 && keys_told(
        before,
        Lowering { rows: before.rows, ..after },
        names,
        rest.keys@.drop_last(),
    )
    &&& proved_in(before) && !before.rows && keys_covered(before, names) ==> grows(
        before,
        Lowering { rows: before.rows, ..after },
    )
}

/// Whether a window is of the kind that `match` says.
pub(super) open spec fn same_kind(kind: WindowKind, asked: Windows) -> bool {
    match kind {
        WindowKind::Tumbling => asked is Tumbling,
        WindowKind::Hop => asked is Hop,
        WindowKind::After(_) => asked is After,
        WindowKind::Before(_) => asked is Before,
    }
}

// ---- The sources
/// Whether a lowering is of a query with no stage before it.
pub(super) open spec fn no_stages(l: Lowering) -> bool {
    forall|v: Text| #[trigger] l.stages.at(v) is None
}

// ---- What `events` starts with
/// Whether a lowering has read nothing yet, as `Lowering::new` makes one of a rule.
pub(super) open spec fn is_new(l: Lowering) -> bool {
    &&& proved_in(l)
    &&& !l.search
    &&& l.inputs@.len() == 0
    &&& l.placeholders.entries().len() == 0
    &&& !l.rows
    &&& forall|v: Text| !#[trigger] l.outcomes.has(v)
    &&& l.defined.entries().len() == 0
    &&& l.matched@.len() == 0
    &&& forall|v: Text| !#[trigger] l.keys.has(v)
    &&& no_stages(l)
}

/// Whether the names of a query are told apart: what a line of `events` assigns is no event
/// variable, no table and no variable of `outcome`; nothing is read behind `condition`, there is no
/// `setup`; and there is one `match` at most, which lists placeholders that such lines assign and
/// fields that are proved. The reader takes a query for wrong whose `$x` is two of these, and the
/// rule of `yaral::rule_asked` is such a query.
pub(super) open spec fn starts_plainly(query: Query) -> bool {
    &&& nothing_later(query)
    &&& query.setup@.len() == 0
    &&& query.matched@.len() <= 1
    &&& forall|i: int, x: Text| #[trigger]
        defines(query, i, x) ==> !names_input(query, x) && !lines_assign(query.outcome@, x)
    &&& forall|k: int|
        0 <= k < match_by(query).len() ==> match (#[trigger] match_by(query)[k]).is {
            Kind::Variable(x) => assigns(query, x@),
            _ => covered(match_by(query)[k], 0),
        }
}

/// The input of a variable is found just where it has one.
pub(super) proof fn lemma_input_from(inputs: Seq<Input>, v: Text, from: int)
    requires
        0 <= from,
    ensures
        input_from(inputs, v, from) is None ==> forall|i: int|
            from <= i < inputs.len() ==> (#[trigger] inputs[i]).var@ != v,
        input_from(inputs, v, from) matches Some(i) ==> from <= i < inputs.len() && inputs[i].var@
            == v,
    decreases inputs.len() - from,
{
    if from < inputs.len() {
        lemma_input_from(inputs, v, from + 1);
    }
}

/// A name in the parts of some parts is in those of one of them.
pub(super) proof fn lemma_read_of(parts: Seq<Part>, k: int)
    requires
        0 <= k < preorders(parts).len(),
    ensures
        exists|i: int, n: int|
            0 <= i < parts.len() && 0 <= n < preorder(parts[i]).len() && #[trigger] preorder(
                parts[i],
            )[n] == preorders(parts)[k],
    decreases parts.len(),
{
    let less = preorders(parts.drop_last());
    if k < less.len() {
        lemma_read_of(parts.drop_last(), k);
        let (i, n) = choose|i: int, n: int|
            0 <= i < parts.drop_last().len() && 0 <= n < preorder(parts.drop_last()[i]).len()
                && #[trigger] preorder(parts.drop_last()[i])[n] == less[k];
        assert(preorder(parts[i])[n] == preorders(parts)[k]);
    } else {
        let end = parts.len() - 1;
        assert(preorder(parts[end])[k - less.len()] == preorders(parts)[k]);
    }
}

/// What a part reads it is, or one of those right under it reads it.
pub(super) proof fn lemma_read_under(part: Part, v: Text)
    requires
        reads_name(part, v),
    ensures
        is_of(part, v) || exists|i: int|
            0 <= i < children(part).len() && reads_name(#[trigger] children(part)[i], v),
{
    lemma_preorder(part);
    let all = preorder(part);
    let k = choose|k: int| 0 <= k < all.len() && is_of(#[trigger] all[k], v);
    if k > 0 {
        assert(all[k] == preorders(children(part))[k - 1]);
        lemma_read_of(children(part), k - 1);
        let (i, n) = choose|i: int, n: int|
            0 <= i < children(part).len() && 0 <= n < preorder(children(part)[i]).len()
                && #[trigger] preorder(children(part)[i])[n] == all[k];
        assert(is_of(preorder(children(part)[i])[n], v));
        assert(reads_name(children(part)[i], v));
    } else {
        assert(all[0] == part);
    }
}

/// A comparison reads the field on either side of it.
pub(super) proof fn lemma_side_read(part: Part, path: Path)
    requires
        part.is matches Kind::Compare(a, _, b, _) && (a.is == Kind::Field(path) || b.is
            == Kind::Field(path)),
    ensures
        reads_name(part, path.of@),
{
    if let Kind::Compare(a, _, b, _) = part.is {
        let of = children(part);
        assert(of =~= seq![*a, *b]);
        lemma_preorder(part);
        lemma_preorder(*a);
        lemma_preorder(*b);
        assert(of.drop_last() =~= seq![*a]);
        assert(seq![*a].drop_last() =~= Seq::<Part>::empty());
        assert(preorders(seq![*a]) =~= preorder(*a)) by {
            assert(preorders(Seq::<Part>::empty()) =~= Seq::<Part>::empty());
        }
        assert(preorders(of) == preorders(seq![*a]) + preorder(*b));
        let all = preorder(part);
        assert(all =~= seq![part] + (preorder(*a) + preorder(*b)));
        assert(all[1] == *a);
        assert(all[1 + preorder(*a).len() as int] == *b);
        if a.is == Kind::Field(path) {
            assert(is_of(all[1], path.of@));
        } else {
            assert(is_of(all[1 + preorder(*a).len() as int], path.of@));
        }
    }
}

/// A field that a line of `events` compares is of a variable that has an input.
proof fn lemma_line_found(first: Lowering, query: Query, i: int, path: Path)
    requires
        are_found(first.inputs@, query),
        is_line(query, i),
        reads_name(line_at(query, i), path.of@),
    ensures
        names_input(query, path.of@),
        input_of(first, path.of@) matches Some(n) && 0 <= n <= usize::MAX && n
            < first.inputs@.len(),
{
    assert(said_by(query.events@[i]) == Some(line_at(query, i)));
    assert(names_input(query, path.of@));
    lemma_input_from(first.inputs@, path.of@, 0);
    assert(has_var(first.inputs@, path.of@));
    assert(first.inputs@.len() == first.inputs.len());
}

/// What is asked of the lowering that `events` is read with ([`starts_right`]) holds where a new
/// one reads a query whose names are told apart.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_starts(
    before: Lowering,
    first: Lowering,
    then: Lowering,
    query: Query,
    after: Lowering,
    read: Read,
)
    requires
        read_by(before, first, then, query, after, read),
        is_new(before),
        starts_plainly(query),
        plain_lines(query),
        ordinary_lines(query),
    ensures
        starts_right(first, then, after, query),
        sources_plain(query) ==> inputs_sourced(query, first.inputs@),
        !after.search,
        after.optional == then.optional,
        btree_set_inv(&after.optional),
        after.profile == before.profile,
        after.session.source() == before.session.source(),
        // So the keys of `match` are worth what it lists ([`keys_told`]).
        keys_covered(then, read.names@),
        proved_in(then),
        !then.rows,
        grows(then, Lowering { rows: false, ..after }),
{
    hide(are_sorted);
    hide(covered);
    assert(one_each(first, query)) by {
        assert forall|i: int| #[trigger] is_line(query, i) implies !(line_at(
            query,
            i,
        ).is is And) by {
            if defined(line_at(query, i)) is None {
                assert(is_test(query, i));
            }
        }
        assert forall|i: int, x: Text| #[trigger] defines(query, i, x) implies input_of(
            first,
            x,
        ) is None && !first.outcomes.has(x) && (input_of(
            first,
            defined(line_at(query, i))->Some_0.1.of@,
        ) matches Some(n) && 0 <= n <= usize::MAX) by {
            let path = defined(line_at(query, i))->Some_0.1;
            lemma_side_read(line_at(query, i), path);
            lemma_line_found(first, query, i, path);
            lemma_input_from(first.inputs@, x, 0);
            if let Some(n) = input_of(first, x) {
                assert(names_input(query, first.inputs@[n].var@));
            }
        }
    }
    assert(finds_inputs(first, query)) by {
        assert forall|i: int| #[trigger] is_test(query, i) implies (compared(
            line_at(query, i),
        ) matches Some(path) ==> (input_of(first, path.of@) matches Some(n) && 0 <= n
            <= usize::MAX)) by {
            if let Some(path) = compared(line_at(query, i)) {
                let part = line_at(query, i);
                assert(super::lone::own_line(part, path));
                let k = choose|k: int|
                    0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is
                        == Kind::Field(path);
                assert(is_of(preorder(part)[k], path.of@));
                lemma_line_found(first, query, i, path);
            }
        }
    }
    lemma_events_made(first, then, query, read.events, read.events);
    let m = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.now == read.events && m.last == read.events
            && m.was.inputs == first.inputs && m.was.rows == first.rows && m.was.profile
            == first.profile && finds_inputs(m.was, query) && m.was.session.source()
            == first.session.source();
    assert(grows(m.mid, m.is));
    assert(grows(m.is, m.l));
    lemma_keys_there(then, m, query, read.names@);
}

/// The lowering that has read `events` and `match` reads each variable of `match` and of `outcome`
/// by its name on the rows of the groups.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_names_read(
    before: Lowering,
    first: Lowering,
    then: Lowering,
    query: Query,
    after: Lowering,
    read: Read,
)
    requires
        read_by(before, first, then, query, after, read),
        is_new(before),
        starts_plainly(query),
        plain_lines(query),
        ordinary_lines(query),
    ensures
        names_read(after, query),
        keys_said(after, query),
        outcomes_said(after, query),
{
    hide(are_sorted);
    hide(covered);
    hide(finds_inputs);
    hide(one_each);
    hide(are_found);
    lemma_starts(before, first, then, query, after, read);
    lemma_events_made(first, then, query, read.events, read.events);
    let m = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.now == read.events && m.last == read.events
            && m.was.outcomes == first.outcomes && m.was.keys == first.keys && finds_inputs(
            m.was,
            query,
        );
    assert(grows(m.mid, m.is));
    assert(grows(m.is, m.l));
    lemma_keys_there(then, m, query, read.names@);
    assert(grows(then, Lowering { rows: then.rows, ..after }));
    assert(after.outcomes == first.outcomes && after.keys == first.keys);
    assert(names_first(before, query, first, read.names@));
    assert forall|v: Text| #[trigger] in_match(query, v) implies after.keys.has(v) by {
        let k = choose|k: int|
            0 <= k < match_by(query).len() && ((#[trigger] match_by(
                query,
            )[k]).is matches Kind::Variable(x) && x@ == v);
        assert(match_by(query) == query.matched@[0].by@);
        assert(is_named_by(query.matched@[0].by@[k], v));
        assert(has_name(read.names@, v));
    }
    assert forall|v: Text| #[trigger] after.keys.has(v) implies in_match(query, v) || names_field(
        query,
        v,
    ) by {
        assert(has_name(read.names@, v));
        let n = choose|n: int| 0 <= n < read.names@.len() && (#[trigger] read.names@[n]).0@ == v;
        assert(has_named(query, read.names@[n]));
        let (c, i) = choose|c: int, i: int|
            0 <= c < query.matched@.len() && 0 <= i < query.matched@[c].by@.len() && names_part(
                read.names@[n],
                #[trigger] query.matched@[c].by@[i],
            ) && may_name(query.matched@[c].by@[i], read.names@[n].0@);
        assert(match_by(query) == query.matched@[c].by@);
        if !(match_by(query)[i].is is Field) {
            assert(match_by(query)[i].is matches Kind::Variable(x) && x@ == v);
        }
    }
    assert forall|k: int, v: Text|
        0 <= k < match_by(query).len() && #[trigger] is_named_by(
            match_by(query)[k],
            v,
        ) implies result_column(after, v, Ctx::Grouped) by {
        assert(match_by(query) == query.matched@[0].by@);
        assert(is_named_by(query.matched@[0].by@[k], v));
        assert(has_name(read.names@, v));
        let n = choose|n: int| 0 <= n < read.names@.len() && (#[trigger] read.names@[n]).0@ == v;
        assert(after.keys.has(v));
        lemma_variable_there(then, m, query, k, v);
    }
}

/// A variable that `match` lists is a placeholder once `events` is read.
pub(super) proof fn lemma_variable_there(then: Lowering, m: Lines, query: Query, k: int, v: Text)
    requires
        made_right(m, query),
        finds_inputs(m.was, query),
        m.l == then,
        then.placeholders == m.mid.placeholders,
        starts_plainly(query),
        0 <= k < match_by(query).len(),
        is_named_by(match_by(query)[k], v),
    ensures
        then.placeholders.at(v) is Some,
{
    let x = v;
    assert(assigns(query, x));
    let e = choose|e: int| #[trigger] defines(query, e, x);
    assert(is_line(query, e));
    assert(m.at.contains(e));
    let n = choose|n: int| 0 <= n < m.at.len() && m.at[n] == e;
    assert(line_at(query, m.at[n]) == *m.lines[n]);
    let path = defined(line_at(query, e))->Some_0.1;
    let input = input_of(m.was, path.of@)->Some_0;
    let other = match line_at(query, e).is {
        Kind::Compare(a, _, b, _) => if a.is == Kind::Field(path) {
            *a
        } else {
            *b
        },
        _ => arbitrary(),
    };
    assert(says_side(*m.lines[n], x, other));
    assert(gives_field(m.was, *m.lines[n], x, input as usize));
    let a = lemma_line_marked(
        m.was,
        m.mid,
        m.is,
        m.lines,
        m.none,
        m.had,
        m.sides,
        m.steps,
        m.by,
        n as usize,
        x,
        input as usize,
    );
    lemma_at_some(m.mid.placeholders, a);
}

/// A query whose `match` lists a variable first groups.
pub(super) proof fn lemma_groups(before: Lowering, query: Query, after: Lowering, read: Read)
    requires
        is_read(before, query, after, read),
        match_by(query).len() > 0,
        match_by(query)[0].is is Variable,
    ensures
        read.grouped,
        read.rest.keys@.len() > 0,
        read.rest.window matches Some(w) ==> (window_of(query) matches Some(asked) && asked.seconds
            == Some(w.seconds) && w.seconds > 0 && same_kind(w.kind, asked.kind)),
        lowers_window(query) && timed_unsplit(after) ==> read.rest.window is Some,
{
    hide(grows);
    hide(are_sorted);
    hide(proved_in);
    hide(keys_covered);
    hide(are_found);
}

/// Each name of `match` has its value once `events` is read.
proof fn lemma_keys_there(
    then: Lowering,
    m: Lines,
    query: Query,
    names: Seq<(String, Option<&Part>)>,
)
    requires
        made_right(m, query),
        finds_inputs(m.was, query),
        m.l == then,
        then.placeholders == m.mid.placeholders,
        starts_plainly(query),
        forall|i: int| 0 <= i < names.len() ==> has_part(query, #[trigger] names[i]),
    ensures
        keys_covered(then, names),
{
    hide(covered);
    assert forall|i: int| 0 <= i < names.len() implies match (#[trigger] names[i]).1 {
        Some(expr) => covered(*expr, 0),
        None => then.placeholders.at(names[i].0@) is Some,
    } by {
        let (c, k) = choose|c: int, k: int|
            0 <= c < query.matched@.len() && 0 <= k < query.matched@[c].by@.len() && names_part(
                names[i],
                #[trigger] query.matched@[c].by@[k],
            );
        assert(c == 0);
        let part = match_by(query)[k];
        assert(part == query.matched@[c].by@[k]);
        if names[i].1 is None {
            assert(part.is matches Kind::Variable(x) && x@ == names[i].0@);
            assert(is_named_by(part, names[i].0@));
            lemma_variable_there(then, m, query, k, names[i].0@);
        }
    }
}

// ---- The joins
/// Whether a query has an event variable, a window of `match` that is not before or after an event,
/// and nothing behind its `condition`.
pub(super) open spec fn joins_some(query: Query) -> bool {
    &&& ends_there(query)
    &&& exists|v: Text| #[trigger] names_input(query, v)
    &&& window_of(query) matches Some(w) ==> !(w.kind is After) && !(w.kind is Before)
}

/// Whether a part is a variable, `$e`, or asks for a count of it that no events do not have.
pub(super) open spec fn part_asks(part: Part, v: Text) -> bool {
    of_part(part) == Some((v, false))
}

/// Whether a line of `condition` is such a part, or an `and` of which one is.
pub(super) open spec fn line_asks(line: Line, v: Text) -> bool {
    line.says matches Says::Part(part) && (part_asks(part, v) || (part.is matches Kind::And(of)
        && exists|m: int| 0 <= m < of@.len() && part_asks(#[trigger] of@[m], v)))
}

/// Whether `condition` asks for an event of each variable of the query, as `$e1 and #e2 > 3`.
pub(super) open spec fn asks_each(query: Query) -> bool {
    forall|v: Text| #[trigger]
        names_input(query, v) ==> exists|k: int|
            0 <= k < query.condition@.len() && line_asks(#[trigger] query.condition@[k], v)
}

/// One part that needs an input is one of those that do.
proof fn lemma_one_needs(l: Lowering, parts: Seq<Part>, depth: u32, i: usize, m: int)
    requires
        0 <= m < parts.len(),
        needs(l, parts[m], true, depth, i),
    ensures
        needing(l, parts, true, depth, i) >= 1,
    decreases parts.len(),
{
    if m < parts.len() - 1 {
        assert(parts.drop_last()[m] == parts[m]);
        lemma_one_needs(l, parts.drop_last(), depth, i, m);
    }
}

/// A line that asks for an event of a variable needs its input.
proof fn lemma_asks_needs(l: Lowering, line: Line, v: Text, i: usize)
    requires
        line_asks(line, v),
        stands_on(l, v, i),
    ensures
        line_needs(l, line, i),
{
    if let Says::Part(part) = line.says {
        if !part_asks(part, v) {
            if let Kind::And(of) = part.is {
                let m = choose|m: int| 0 <= m < of@.len() && part_asks(#[trigger] of@[m], v);
                assert(needs(l, of@[m], true, 1, i));
                lemma_one_needs(l, of@, 1, i, m);
            }
        }
    }
}

/// No event may be absent of a query whose `condition` asks for one of each variable: so the
/// lowering finds it, whatever lowering that is.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_none_absent(
    before: Lowering,
    first: Lowering,
    then: Lowering,
    query: Query,
    after: Lowering,
    read: Read,
)
    requires
        read_by(before, first, then, query, after, read),
        is_new(before),
        starts_plainly(query),
        joins_some(query),
        asks_each(query),
        plain_lines(query),
        ordinary_lines(query),
    ensures
        all_there(after),
{
    lemma_starts(before, first, then, query, after, read);
    assert(are_found(first.inputs@, query)) by {
        assert(nothing_later(query) && query.setup@.len() == 0);
    }
    lemma_events_made(first, then, query, read.events, read.events);
    let m = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.now == read.events && m.last == read.events
            && m.was.inputs == first.inputs && m.was.rows == first.rows && m.was.search
            == first.search && finds_inputs(m.was, query);
    assert(grows(m.mid, m.is));
    assert(grows(m.is, m.l));
    lemma_asks_each(m, query);
}

/// The same of the lowering that the lines are read with.
proof fn lemma_asks_each(m: Lines, query: Query)
    requires
        made_right(m, query),
        are_found(m.was.inputs@, query),
        joins_some(query),
        asks_each(query),
    ensures
        all_there(m.mid),
{
    hide(line_asks);
    hide(line_needs);
    assert(absent_found(m.mid, query.condition@));
    let inputs = m.was.inputs@;
    assert(m.mid.inputs@ == inputs);
    assert forall|i: usize| !(#[trigger] m.mid.optional@.contains(i)) by {
        if m.mid.optional@.contains(i) {
            let v = inputs[i as int].var@;
            let u = choose|u: Text| #[trigger] names_input(query, u);
            assert(names_input(query, v));
            lemma_input_from(inputs, v, 0);
            assert(input_of(m.mid, v) == Some(i as int));
            let k = choose|k: int|
                0 <= k < query.condition@.len() && line_asks(#[trigger] query.condition@[k], v);
            lemma_asks_needs(m.mid, query.condition@[k], v, i);
        }
    }
    assert(m.mid.optional@ =~= Set::<usize>::empty());
}

/// Whether a query has two event variables at least, a window of `match` that is not before or
/// after an event, and nothing behind its `condition`.
pub(super) open spec fn joins_two(query: Query) -> bool {
    &&& ends_there(query)
    &&& exists|v: Text, u: Text|
        v != u && #[trigger] names_input(query, v) && #[trigger] names_input(query, u)
    &&& window_of(query) matches Some(w) ==> !(w.kind is After) && !(w.kind is Before)
}

/// The joins of such a query are plain, where its lines are ordinary and each event has to be
/// there.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joins_plainly(
    before: Lowering,
    first: Lowering,
    then: Lowering,
    query: Query,
    after: Lowering,
    last: Lowering,
    read: Read,
)
    requires
        read_by(before, first, then, query, after, read),
        is_new(before),
        starts_plainly(query),
        joins_some(query),
        plain_lines(query),
        ordinary_lines(query),
        starts_right(first, then, after, query),
        comes_before(after, last),
        proved_in(last),
        !after.search,
        all_there(last),
    ensures
        joins_plainly(last, read.events, query, read.rest.window),
{
    hide(are_sorted);
    hide(covered);
    hide(all_there);
    hide(starts_plainly);
    assert(nothing_later(query) && query.setup@.len() == 0) by {
        reveal(starts_plainly);
    }
    lemma_events_made(first, then, query, read.events, read.events);
    let m = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.now == read.events && m.last == read.events
            && m.was.inputs == first.inputs && m.was.rows == first.rows && m.was.search
            == first.search && finds_inputs(m.was, query);
    assert(grows(m.mid, m.is));
    assert(grows(m.is, m.l));
    assert(widens(after, Lowering { defined: after.defined, ..last }));
    let v = choose|v: Text| #[trigger] names_input(query, v);
    assert(has_var(first.inputs@, v));
    assert(then.inputs@.len() == first.inputs@.len());
    assert(read.events.wheres@.len() == 0) by {
        if m.sorting.wheres.len() > 0 {
            let n = m.sorting.wheres[0];
            assert(m.sorting.places[n] is Where);
        }
    }
    assert(last.search == after.search);
    assert(events_sized(last, read.events)) by {
        assert(read.events.bound@.len() == first.inputs@.len());
        assert(read.events.filters@.len() == first.inputs@.len());
    }
    if let Some(w) = read.rest.window {
        assert(pivot_of(w.kind) is None);
    }
    assert(last.inputs@.len() > 0);
}

/// Whether no name of an input has a dot in it, starts with a `$` or is empty, as the reader gives
/// the names of variables.
pub(super) open spec fn names_plain(query: Query) -> bool {
    forall|v: Text| #[trigger]
        names_input(query, v) ==> v.len() > 0 && v[0] != '$' && forall|k: int|
            0 <= k < v.len() ==> #[trigger] v[k] != '.'
}

/// The inputs of the joins are told apart by their names.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_named_apart(query: Query, was: Seq<Input>, l: Lowering, chain: Chained)
    requires
        names_plain(query),
        are_found(was, query),
        was.len() > 1,
        l.inputs@.len() == was.len(),
        forall|i: int|
            0 <= i < was.len() ==> (#[trigger] l.inputs@[i]).var == was[i].var && l.inputs@[i].shown
                == was[i].shown,
        chain.len() == was.len(),
        was.len() <= usize::MAX,
        forall|a: int| 0 <= a < chain.len() ==> (#[trigger] chain[a]).0 < was.len(),
        forall|k: usize| k < was.len() ==> #[trigger] is_joined(chain, k),
    ensures
        named_apart(inputs_at(l, chain)),
{
    let at = Seq::new(chain.len(), |i: int| chain[i].0 as int);
    assert forall|k: int| 0 <= k < at.len() implies #[trigger] at.contains(k) by {
        assert(is_joined(chain, k as usize));
        let a = choose|a: int| 0 <= a < chain.len() && (#[trigger] chain[a]).0 == k as usize;
        assert(at[a] == k);
    }
    lemma_all_once(at);
    let inputs = inputs_at(l, chain);
    assert forall|i: int| 0 <= i < inputs.len() implies (#[trigger] inputs[i]).shown@
        == was[at[i]].var@ && names_input(query, was[at[i]].var@) by {
        assert(at[i] == chain[i].0);
        assert(l.inputs@[at[i]].shown == was[at[i]].shown);
    }
    assert forall|i: int, j: int| 0 <= i < inputs.len() && 0 <= j < inputs.len() && i != j implies (
    #[trigger] inputs[i]).shown@ != (#[trigger] inputs[j]).shown@ by {
        assert(at[i] != at[j]);
        if at[i] < at[j] {
            assert(was[at[i]].var@ != was[at[j]].var@);
        } else {
            assert(was[at[j]].var@ != was[at[i]].var@);
        }
    }
}

/// As many numbers as there are below some number, each of these among them, are all different.
proof fn lemma_all_once(at: Seq<int>)
    requires
        forall|k: int| 0 <= k < at.len() ==> #[trigger] at.contains(k),
    ensures
        at.no_duplicates(),
{
    let n = at.len() as int;
    let all = vstd::set_lib::set_int_range(0, n);
    vstd::set_lib::lemma_int_range(0, n);
    assert(all.subset_of(at.to_set())) by {
        assert forall|k: int| #[trigger] all.contains(k) implies at.to_set().contains(k) by {
            assert(at.contains(k));
        }
    }
    at.lemma_cardinality_of_set();
    vstd::set_lib::lemma_len_subset(all, at.to_set());
    at.lemma_no_dup_set_cardinality();
}

} // verus!
