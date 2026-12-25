//! Where a regular expression leads (specs/mir.md, "Regular expressions",
//! "Matching"): the first wanted one of its outcomes, in their order.
//!
//! What is still to be tried is a list of states, each with what is left to do
//! from there. A step takes the first and puts in its place what it leads to,
//! so the outcomes of the list stay the ones that were asked for.

use vstd::prelude::*;

use opentide_semantics::pattern::How;
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    State, Tree, Want, and_go_on, and_hold, and_meet, and_then, behind_pass, each, elsewhere,
    first_of, holding, leads_here, less, numbers, only, outcomes, passes, stands, wanted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use crate::budget::Budget;
use crate::given::{Ended, Lacks};
use crate::place::is_at;
use crate::tree::{Node, is_taken, same_as};
#[cfg(verus_keep_ghost)]
use crate::tree::{count_of, in_order, is_behind, tree_of};

/// A place in the text, and where the text of each group stands.
#[verus_verify]
pub(crate) struct Stand {
    /// The place.
    pub(crate) at: usize,
    /// The groups, the first having the number 1.
    pub(crate) groups: Vec<Option<(usize, usize)>>,
}

/// Which outcome is looked for.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) enum Wants {
    /// Any.
    Any,
    /// One that ends here.
    EndsAt(usize),
    /// One that ends behind this place.
    Past(usize),
}

/// Something that is left to do from a state.
#[verus_verify]
pub(crate) enum Todo {
    /// To take a part of the pattern.
    Node(usize),
    /// To note what a group holds, that started here.
    Close(usize, usize),
    /// To take the passes of a repetition.
    Pass(Passes),
    /// To go on behind one, that started here.
    After(Passes, usize),
    /// To see that this part leads here too, from that state.
    Meets(usize, Stand),
    /// To go wherever this part does not lead, from this place on.
    Elsewhere(usize, usize),
    /// To take so many digits of a number or more: its least and greatest value,
    /// and how many digits it has.
    Numbers(u64, u64, usize, usize),
}

/// The passes that a repetition has still to take.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Passes {
    /// Of what.
    of: usize,
    /// At least.
    least: u32,
    /// At most.
    most: Option<u32>,
    /// Whether it prefers to stop.
    lazy: bool,
    /// Whether an empty one counts only as the first.
    once: bool,
    /// Whether one was taken.
    later: bool,
}

/// A state to go on from: what is left to do, by the place of its first cell,
/// and how many cells there were.
#[verus_verify]
struct Entry {
    todo: Option<usize>,
    state: Stand,
    mark: usize,
}

/// What a step leads to.
#[verus_verify]
enum Next {
    /// Nowhere.
    None,
    /// Here.
    One(Option<usize>, Stand),
    /// To the first, and then to the second.
    Two(Option<usize>, Stand, Option<usize>, Stand),
}

/// Something to do, and what is to do behind it.
type Cells = Vec<(Todo, Option<usize>)>;

/// How many cells and states are held at a time.
#[verus_verify]
const CHUNK: usize = 1024;

verus! {

/// The groups, as the definition has them.
pub open spec fn groups_of(of: Seq<Option<(usize, usize)>>) -> Seq<Option<(nat, nat)>> {
    of.map_values(
        |g: Option<(usize, usize)>|
            match g {
                Some((a, b)) => Some((a as nat, b as nat)),
                None => None,
            },
    )
}

/// A state, as the definition has it.
pub open(crate) spec fn state_of(of: Stand) -> State {
    State { at: of.at as nat, groups: groups_of(of.groups@) }
}

/// The same of one that may not be.
pub open(crate) spec fn state_if(of: Option<Stand>) -> Option<State> {
    match of {
        Some(x) => Some(state_of(x)),
        None => None,
    }
}

/// What is wanted, as the definition has it.
pub open(crate) spec fn want_of(of: Wants) -> Want {
    match of {
        Wants::Any => Want::Any,
        Wants::EndsAt(at) => Want::EndsAt(at as nat),
        Wants::Past(at) => Want::Past(at as nat),
    }
}

/// Where the passes of a repetition lead.
spec fn pass(of: Seq<Node>, s: Text, p: Passes, st: State) -> Seq<State> {
    passes(
        tree_of(of, p.of as nat),
        s,
        p.least as nat,
        count_of(p.most),
        p.lazy,
        p.once,
        p.later,
        st,
    )
}

/// Where they lead behind one that started here.
spec fn after(of: Seq<Node>, s: Text, p: Passes, from: nat, x: State) -> Seq<State> {
    behind_pass(
        tree_of(of, p.of as nat),
        s,
        p.least as nat,
        count_of(p.most),
        p.lazy,
        p.once,
        p.later,
        from,
        x,
    )
}

/// Where something that is left to do leads.
pub(crate) closed spec fn does(of: Seq<Node>, s: Text, t: Todo, st: State) -> Seq<State> {
    match t {
        Todo::Node(i) => outcomes(tree_of(of, i as nat), s, st),
        Todo::Close(number, from) => seq![holding(st, number as nat, from as nat)],
        Todo::Pass(p) => pass(of, s, p, st),
        Todo::After(p, from) => after(of, s, p, from as nat, st),
        Todo::Meets(i, from) => if first_of(
            outcomes(tree_of(of, i as nat), s, state_of(from)),
            Want::EndsAt(st.at),
        ) is Some {
            seq![st]
        } else {
            Seq::empty()
        },
        Todo::Elsewhere(i, to) => elsewhere(
            outcomes(tree_of(of, i as nat), s, st),
            st,
            to as nat,
            s.len(),
        ),
        Todo::Numbers(low, high, wide, many) => numbers(
            s,
            st,
            low as nat,
            high as nat,
            wide as nat,
            many as nat,
        ),
    }
}

/// Where a list of such things leads.
spec fn over(of: Seq<Node>, s: Text, list: Seq<Todo>, st: State) -> Seq<State>
    decreases list.len(), 0nat,
{
    if list.len() == 0 {
        seq![st]
    } else {
        over_all(of, s, list.skip(1), does(of, s, list[0], st))
    }
}

/// Where it leads from each of some states in order.
spec fn over_all(of: Seq<Node>, s: Text, list: Seq<Todo>, from: Seq<State>) -> Seq<State>
    decreases list.len(), from.len() + 1,
{
    if from.len() == 0 {
        Seq::empty()
    } else {
        over(of, s, list, from[0]) + over_all(of, s, list, from.skip(1))
    }
}

/// The list that starts at a cell.
spec fn list_of(cells: Seq<(Todo, Option<usize>)>, at: Option<usize>) -> Seq<Todo>
    decreases
            (match at {
                Some(i) => i + 1,
                None => 0,
            }),
{
    match at {
        Some(i) if i < cells.len() => seq![cells[i as int].0] + match cells[i as int].1 {
            Some(j) if j < i => list_of(cells, Some(j)),
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// Whether what is to do is about parts up to this one.
pub(crate) closed spec fn is_within(t: Todo, top: usize) -> bool {
    match t {
        Todo::Node(i) => i <= top,
        Todo::Pass(p) | Todo::After(p, _) => p.of <= top,
        Todo::Meets(i, _) | Todo::Elsewhere(i, _) => i < top,
        _ => true,
    }
}

/// Whether the cells are lists of such things.
spec fn are_lists(cells: Seq<(Todo, Option<usize>)>, top: usize) -> bool {
    forall|i: int|
        0 <= i < cells.len() ==> is_within((#[trigger] cells[i]).0, top) && (
        cells[i].1 matches Some(j) ==> j < i)
}

/// Whether a list starts before a place.
spec fn starts_in(todo: Option<usize>, size: int) -> bool {
    todo matches Some(i) ==> i < size
}

/// More cells change no list that was there.
proof fn lemma_list(a: Seq<(Todo, Option<usize>)>, b: Seq<(Todo, Option<usize>)>, at: Option<usize>)
    requires
        a.is_prefix_of(b),
        starts_in(at, a.len() as int),
    ensures
        list_of(a, at) == list_of(b, at),
    decreases
            (match at {
                Some(i) => i + 1,
                None => 0,
            }),
{
    if let Some(i) = at {
        assert(a[i as int] == b[i as int]);
        if let Some(j) = a[i as int].1 {
            if j < i {
                lemma_list(a, b, Some(j));
            }
        }
    }
}

/// Where all that is still to be tried leads, the last first.
spec fn all_over(
    of: Seq<Node>,
    s: Text,
    cells: Seq<(Todo, Option<usize>)>,
    entries: Seq<Entry>,
) -> Seq<State>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Seq::empty()
    } else {
        over(of, s, list_of(cells, entries.last().todo), state_of(entries.last().state)) + all_over(
            of,
            s,
            cells,
            entries.drop_last(),
        )
    }
}

/// Whether each list to go on with was there before the entries behind it.
spec fn are_entries(entries: Seq<Entry>, size: int) -> bool {
    &&& forall|i: int|
        0 <= i < entries.len() ==> starts_in((#[trigger] entries[i]).todo, entries[i].mark as int)
            && entries[i].mark <= size
    &&& forall|i: int, j: int|
        0 <= i < j < entries.len() ==> (#[trigger] entries[i]).mark <= (#[trigger] entries[j]).mark
}

/// The states of the same entries, whatever cells are added.
proof fn lemma_all_over(
    of: Seq<Node>,
    s: Text,
    a: Seq<(Todo, Option<usize>)>,
    b: Seq<(Todo, Option<usize>)>,
    entries: Seq<Entry>,
)
    requires
        a.is_prefix_of(b),
        forall|i: int|
            0 <= i < entries.len() ==> starts_in((#[trigger] entries[i]).todo, a.len() as int),
    ensures
        all_over(of, s, a, entries) == all_over(of, s, b, entries),
    decreases entries.len(),
{
    if entries.len() > 0 {
        assert(entries.last() == entries[entries.len() - 1]);
        lemma_list(a, b, entries.last().todo);
        assert forall|i: int| 0 <= i < entries.drop_last().len() implies starts_in(
            (#[trigger] entries.drop_last()[i]).todo,
            a.len() as int,
        ) by {
            assert(entries.drop_last()[i] == entries[i]);
        }
        lemma_all_over(of, s, a, b, entries.drop_last());
    }
}

/// The first wanted of two lists of outcomes.
pub(crate) proof fn lemma_first(a: Seq<State>, b: Seq<State>, want: Want)
    ensures
        first_of(a + b, want) == match first_of(a, want) {
            Some(x) => Some(x),
            None => first_of(b, want),
        },
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        lemma_first(a.skip(1), b, want);
    }
}

/// Where one state leads, and none.
proof fn lemma_one(of: Seq<Node>, s: Text, list: Seq<Todo>, x: State)
    ensures
        over_all(of, s, list, seq![x]) == over(of, s, list, x),
        over_all(of, s, list, Seq::empty()) == Seq::<State>::empty(),
{
    assert(seq![x].skip(1) =~= Seq::empty());
    assert(over_all(of, s, list, Seq::empty()) =~= Seq::empty());
    assert(over(of, s, list, x) + Seq::<State>::empty() =~= over(of, s, list, x));
    assert(over_all(of, s, list, seq![x]) == over(of, s, list, seq![x][0]) + over_all(
        of,
        s,
        list,
        seq![x].skip(1),
    ));
}

/// Where two lists of states lead.
proof fn lemma_add(of: Seq<Node>, s: Text, list: Seq<Todo>, a: Seq<State>, b: Seq<State>)
    ensures
        over_all(of, s, list, a + b) == over_all(of, s, list, a) + over_all(of, s, list, b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(over_all(of, s, list, a) + over_all(of, s, list, b) =~= over_all(of, s, list, b));
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        lemma_add(of, s, list, a.skip(1), b);
        assert(over(of, s, list, a[0]) + (over_all(of, s, list, a.skip(1)) + over_all(
            of,
            s,
            list,
            b,
        )) =~= over(of, s, list, a[0]) + over_all(of, s, list, a.skip(1)) + over_all(
            of,
            s,
            list,
            b,
        ));
    }
}

/// Where one thing more to do leads.
proof fn lemma_over(of: Seq<Node>, s: Text, t: Todo, rest: Seq<Todo>, st: State)
    ensures
        over(of, s, seq![t] + rest, st) == over_all(of, s, rest, does(of, s, t, st)),
{
    assert((seq![t] + rest).skip(1) =~= rest);
}

/// Where states lead by way of something to do.
proof fn lemma_chain(
    of: Seq<Node>,
    s: Text,
    t: Todo,
    rest: Seq<Todo>,
    from: Seq<State>,
    then: spec_fn(State) -> Seq<State>,
)
    requires
        forall|x: State| #[trigger] then(x) == does(of, s, t, x),
    ensures
        over_all(of, s, rest, each(from, then)) == over_all(of, s, seq![t] + rest, from),
    decreases from.len(),
{
    if from.len() > 0 {
        lemma_add(of, s, rest, then(from[0]), each(from.skip(1), then));
        lemma_chain(of, s, t, rest, from.skip(1), then);
        lemma_over(of, s, t, rest, from[0]);
    }
}

/// Where it leads when it leads to one state.
proof fn lemma_to_one(of: Seq<Node>, s: Text, t: Todo, rest: Seq<Todo>, st: State, x: State)
    requires
        does(of, s, t, st) == seq![x],
    ensures
        over(of, s, seq![t] + rest, st) == over(of, s, rest, x),
{
    lemma_over(of, s, t, rest, st);
    lemma_one(of, s, rest, x);
}

/// Where it leads when it leads nowhere.
proof fn lemma_to_none(of: Seq<Node>, s: Text, t: Todo, rest: Seq<Todo>, st: State)
    requires
        does(of, s, t, st) == Seq::<State>::empty(),
    ensures
        over(of, s, seq![t] + rest, st) == Seq::<State>::empty(),
{
    lemma_over(of, s, t, rest, st);
    lemma_one(of, s, rest, st);
}

/// To do one thing is to do another, and then a third from each state that one
/// leads to.
proof fn lemma_split(
    of: Seq<Node>,
    s: Text,
    t: Todo,
    a: Todo,
    b: Todo,
    rest: Seq<Todo>,
    st: State,
    then: spec_fn(State) -> Seq<State>,
)
    requires
        does(of, s, t, st) == each(does(of, s, a, st), then),
        forall|x: State| #[trigger] then(x) == does(of, s, b, x),
    ensures
        over(of, s, seq![t] + rest, st) == over(of, s, seq![a] + (seq![b] + rest), st),
{
    lemma_over(of, s, t, rest, st);
    lemma_over(of, s, a, seq![b] + rest, st);
    lemma_chain(of, s, b, rest, does(of, s, a, st), then);
}

/// To do one thing is to do another, or else a third.
proof fn lemma_fork(
    of: Seq<Node>,
    s: Text,
    t: Todo,
    a: Seq<State>,
    b: Seq<State>,
    rest: Seq<Todo>,
    st: State,
)
    requires
        does(of, s, t, st) == a + b,
    ensures
        over(of, s, seq![t] + rest, st) == over_all(of, s, rest, a) + over_all(of, s, rest, b),
{
    lemma_over(of, s, t, rest, st);
    lemma_add(of, s, rest, a, b);
}

} // verus!

/// The same state again.
#[verus_spec(r =>
    ensures
        state_of(r) == state_of(*of),
        r.at == of.at,
)]
fn again(of: &Stand) -> Stand {
    let mut groups: Vec<Option<(usize, usize)>> = Vec::with_capacity(of.groups.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.groups@.len(),
            groups@ == of.groups@.take(i as int),
        decreases of.groups@.len() - i,
    ))]
    while i < of.groups.len() {
        groups.push(of.groups[i]);
        proof! { assert(of.groups@.take(i + 1) =~= of.groups@.take(i as int).push(of.groups@[i as int])); }
        i += 1;
    }
    proof! { assert(of.groups@.take(i as int) =~= of.groups@); }
    Stand { at: of.at, groups }
}

/// Whether an outcome is one that is looked for.
#[verus_spec(r =>
    ensures
        r == wanted(want_of(want), state_of(*x)),
)]
fn is_wanted(want: Wants, x: &Stand) -> bool {
    match want {
        Wants::Any => true,
        Wants::EndsAt(at) => x.at == at,
        Wants::Past(at) => x.at > at,
    }
}

/// Where the text that a group holds ends when it stands here.
#[verus_spec(r =>
    ensures
        match r {
            Some(end) => stands(s@, case, (held.0 as nat, held.1 as nat), at as nat)
                && end == at + held.1 - held.0,
            None => !stands(s@, case, (held.0 as nat, held.1 as nat), at as nat),
        },
)]
fn end_of_same(
    s: &[char],
    case: opentide_semantics::words::Case,
    held: (usize, usize),
    at: usize,
) -> Option<usize> {
    let (from, to) = held;
    if from > to || to > s.len() || at > s.len() || to - from > s.len() - at {
        return None;
    }
    let size = to - from;
    let end = at + size;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            held == (from, to),
            from <= to <= s@.len(),
            size == to - from,
            end == at + size,
            end <= s@.len(),
            k <= size,
            forall|j: int| 0 <= j < k ==> opentide_semantics::pattern::alike(
                case,
                s@[at + j],
                #[trigger] s@[from + j],
            ),
        decreases size - k,
    ))]
    while k < size {
        let same = same_as(case, s[at + k]);
        if !contains(&same, s[from + k]) {
            proof! {
                assert(!opentide_semantics::pattern::alike(case, s@[at + k], s@[from + k]));
            }
            return None;
        }
        k += 1;
    }
    Some(end)
}

/// Whether a character is one of some.
#[verus_spec(r =>
    ensures
        r == of@.contains(c),
)]
fn contains(of: &Vec<char>, c: char) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> of@[j] != c,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == c {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a step gives where an entry leads.
spec fn is_next(
    next: Next,
    of: Seq<Node>,
    s: Text,
    cells: Seq<(Todo, Option<usize>)>,
    leads: Seq<State>,
) -> bool {
    match next {
        Next::None => leads == Seq::<State>::empty(),
        Next::One(todo, x) => {
            &&& starts_in(todo, cells.len() as int)
            &&& leads == over(of, s, list_of(cells, todo), state_of(x))
        },
        Next::Two(a, x, b, y) => {
            &&& starts_in(a, cells.len() as int)
            &&& starts_in(b, cells.len() as int)
            &&& leads == over(of, s, list_of(cells, a), state_of(x)) + over(
                of,
                s,
                list_of(cells, b),
                state_of(y),
            )
        },
    }
}

} // verus!

/// One thing more to do, before the rest.
#[verus_spec(r =>
    requires
        are_lists(old(cells)@, top),
        starts_in(rest, old(cells)@.len() as int),
        is_within(todo, top),
    ensures
        r is Some,
        starts_in(r, final(cells)@.len() as int),
        old(cells)@.is_prefix_of(final(cells)@),
        are_lists(final(cells)@, top),
        list_of(final(cells)@, r) == seq![todo] + list_of(old(cells)@, rest),
        list_of(final(cells)@, rest) == list_of(old(cells)@, rest),
)]
fn before(cells: &mut Cells, todo: Todo, rest: Option<usize>, top: usize) -> Option<usize> {
    let at = cells.len();
    let _ = top;
    cells.push((todo, rest));
    proof! {
        lemma_list(old(cells)@, cells@, rest);
        assert(cells@[at as int] == (todo, rest));
        assert(seq![todo] + Seq::<Todo>::empty() =~= seq![todo]);
    }
    Some(at)
}

verus! {

/// Whether a step gives where one thing to do leads, with the rest behind it.
spec fn is_step(
    r: Result<Next, Ended>,
    of: Seq<Node>,
    s: Text,
    old: Seq<(Todo, Option<usize>)>,
    new: Seq<(Todo, Option<usize>)>,
    t: Todo,
    rest: Option<usize>,
    st: State,
    top: usize,
) -> bool {
    match r {
        Ok(next) => {
            &&& old.is_prefix_of(new)
            &&& are_lists(new, top)
            &&& is_next(next, of, s, new, over(of, s, seq![t] + list_of(old, rest), st))
        },
        Err(why) => is_short(why),
    }
}

/// Whether there is no answer only for want of steps or room.
pub(crate) open spec fn is_short(why: Ended) -> bool {
    why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth)
}

/// Whether a pattern can be followed from a part of it.
pub(crate) open spec fn is_followed(of: Seq<Node>, top: usize) -> bool {
    in_order(of) && top < of.len()
}

} // verus!

verus! {

/// What is not here leads to nothing more, and with nothing left to do each
/// state is where it leads.
proof fn lemma_only_ends(of: Seq<Node>, s: Text, all: Seq<State>)
    ensures
        over_all(of, s, Seq::empty(), all) == all,
    decreases all.len(),
{
    if all.len() > 0 {
        lemma_only_ends(of, s, all.skip(1));
        assert(over(of, s, Seq::empty(), all[0]) == seq![all[0]]);
        assert(seq![all[0]] + all.skip(1) =~= all);
    } else {
        assert(all =~= Seq::empty());
    }
}

/// Where a part leads is where its tree does.
pub(crate) proof fn lemma_node(of: Seq<Node>, s: Text, i: usize, st: State)
    ensures
        does(of, s, Todo::Node(i), st) == outcomes(tree_of(of, i as nat), s, st),
        is_within(Todo::Node(i), i),
{
}

/// More digits write no smaller number.
proof fn lemma_more_digits(s: Text, at: int, a: int, b: int)
    requires
        0 <= at,
        0 <= a <= b,
        at + b <= s.len(),
    ensures
        digits_value(s.subrange(at, at + a)) <= digits_value(s.subrange(at, at + b)),
    decreases b - a,
{
    if a < b {
        lemma_more_digits(s, at, a, b - 1);
        assert(s.subrange(at, at + b).drop_last() =~= s.subrange(at, at + b - 1));
    }
}

/// Past the greatest number there is no other.
proof fn lemma_past(s: Text, st: State, low: nat, high: nat, wide: nat, many: nat)
    requires
        st.at + many <= s.len() ==> digits_value(s.subrange(st.at as int, (st.at + many) as int))
            > high,
    ensures
        numbers(s, st, low, high, wide, many) == Seq::<State>::empty(),
    decreases s.len() + 1 - st.at - many,
{
    if st.at + many <= s.len() {
        if st.at + many + 1 <= s.len() {
            lemma_more_digits(s, st.at as int, many as int, many as int + 1);
        }
        lemma_past(s, st, low, high, wide, many + 1);
        assert(Seq::<State>::empty() + numbers(s, st, low, high, wide, many + 1) =~= Seq::empty());
    }
}

/// How many digits stand at the start of a text, when so many do.
proof fn lemma_digits(s: Text, many: int)
    requires
        0 <= many <= s.len(),
    ensures
        leading(s.take(many)) == many <==> forall|i: int|
            0 <= i < many ==> '0' <= #[trigger] s[i] <= '9',
        leading(s.take(many)) <= many,
    decreases many,
{
    let t = s.take(many);
    if many > 0 {
        let rest = s.skip(1);
        lemma_digits(rest, many - 1);
        assert(t.skip(1) =~= rest.take(many - 1));
        assert(t[0] == s[0]);
        if '0' <= s[0] <= '9' {
            if leading(t) == many {
                assert forall|i: int| 0 <= i < many implies '0' <= #[trigger] s[i] <= '9' by {
                    if i > 0 {
                        assert(s[i] == rest[i - 1]);
                    }
                }
            }
            if forall|i: int| 0 <= i < many ==> '0' <= #[trigger] s[i] <= '9' {
                assert forall|i: int| 0 <= i < many - 1 implies '0' <= #[trigger] rest[i]
                    <= '9' by {
                    assert(rest[i] == s[i + 1]);
                }
            }
        }
    }
}

} // verus!

/// The number so many digits write at a place: `None` when fewer stand there,
/// or when it is past the greatest.
#[verus_spec(r =>
    requires
        high <= 999_999_999,
        many >= 1,
    ensures
        match r {
            Some(n) => at + many <= s@.len() && at + many <= usize::MAX && n <= high
                && leading(s@.subrange(at as int, at + many)) >= many
                && n == digits_value(s@.subrange(at as int, at + many)),
            None => at + many > s@.len() || leading(s@.subrange(at as int, at + many)) < many
                || digits_value(s@.subrange(at as int, at + many)) > high,
        },
)]
fn digits(s: &[char], at: usize, many: usize, high: u64) -> Option<u64> {
    if at > s.len() || many > s.len() - at {
        return None;
    }
    proof_decl! { let ghost end = at + many; }
    let mut n: u64 = 0;
    let mut i: usize = 0;
    proof_decl! { let ghost all = s@.subrange(at as int, at + many); }
    proof! {
        assert(all.take(many as int) =~= all);
        lemma_digits(all, many as int);
        assert(s@.subrange(at as int, at as int) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at + many == end,
            end <= s@.len(),
            end <= usize::MAX,
            i <= many,
            high <= 999_999_999,
            n <= high,
            all == s@.subrange(at as int, at + many),
            leading(all) == many <==> forall|i: int| 0 <= i < many ==> '0' <= #[trigger] all[i] <= '9',
            leading(all) <= many,
            forall|j: int| 0 <= j < i ==> '0' <= #[trigger] all[j] <= '9',
            n == digits_value(s@.subrange(at as int, at + i)),
        decreases many - i,
    ))]
    while i < many {
        let c = s[at + i];
        proof! { assert(all[i as int] == c); }
        if !('0' <= c && c <= '9') {
            return None;
        }
        n = n * 10 + (c as u64 - 48);
        proof! {
            let next = s@.subrange(at as int, at + i + 1);
            assert(next.drop_last() =~= s@.subrange(at as int, at + i));
            assert(next.last() == c);
            assert(n == digits_value(next));
            lemma_more_digits(s@, at as int, i + 1, many as int);
        }
        if n > high {
            return None;
        }
        i += 1;
    }
    Some(n)
}

/// Some digits of a number, and more.
#[verus_spec(r =>
    requires
        are_lists(old(cells)@, top),
        starts_in(rest, old(cells)@.len() as int),
    ensures
        is_step(r, of@, s@, old(cells)@, final(cells)@, Todo::Numbers(low, high, wide, many), rest, state_of(st), top),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::too_many_arguments,
        reason = "each is a part of where the matcher stands"
    )
)]
fn number(
    of: &Vec<Node>,
    s: &[char],
    cells: &mut Cells,
    (low, high, wide, many): (u64, u64, usize, usize),
    rest: Option<usize>,
    st: Stand,
    top: usize,
    budget: &Budget,
) -> Result<Next, Ended> {
    budget.compare(many)?;
    if many == 0 || many == usize::MAX || high > 999_999_999 {
        return Err(Ended::Lacks(Lacks::Budget));
    }
    proof_decl! {
        let ghost t = Todo::Numbers(low, high, wide, many);
        let ghost x = state_of(st);
        let ghost list = list_of(old(cells)@, rest);
        let ghost (l, h, w, m) = (low as nat, high as nat, wide as nat, many as nat);
    }
    let Some(n) = digits(s, st.at, many, high) else {
        proof! {
            if st.at + many <= s@.len() && leading(s@.subrange(st.at as int, st.at + many)) >= many {
                lemma_past(s@, x, l, h, w, m);
            }
            lemma_to_none(of@, s@, t, list, x);
        }
        return Ok(Next::None);
    };
    let is = low <= n && (wide == 0 || wide == many);
    let more = before(cells, Todo::Numbers(low, high, wide, many + 1), rest, top);
    proof! {
        let next = Todo::Numbers(low, high, wide, (many + 1) as usize);
        let here = if is { seq![State { at: x.at + m, groups: x.groups }] } else { Seq::empty() };
        assert(does(of@, s@, t, x) == here + does(of@, s@, next, x));
        lemma_fork(of@, s@, t, here, does(of@, s@, next, x), list, x);
        lemma_over(of@, s@, next, list, x);
        lemma_one(of@, s@, list, State { at: x.at + m, groups: x.groups });
    }
    if !is {
        proof! {
            assert(Seq::<State>::empty() + over(of@, s@, list_of(cells@, more), x)
                =~= over(of@, s@, list_of(cells@, more), x));
        }
        return Ok(Next::One(more, st));
    }
    let there = Stand {
        at: st.at + many,
        ..again(&st)
    };
    Ok(Next::Two(rest, there, more, st))
}

/// The passes of a repetition.
#[verus_spec(r =>
    requires
        are_lists(old(cells)@, top),
        starts_in(rest, old(cells)@.len() as int),
        p.of <= top,
    ensures
        is_step(r, of@, s@, old(cells)@, final(cells)@, Todo::Pass(p), rest, state_of(st), top),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
fn go_on(
    of: &Vec<Node>,
    s: &[char],
    cells: &mut Cells,
    p: Passes,
    rest: Option<usize>,
    st: Stand,
    top: usize,
) -> Result<Next, Ended> {
    proof_decl! {
        let ghost t = Todo::Pass(p);
        let ghost x = state_of(st);
        let ghost list = list_of(old(cells)@, rest);
        let ghost a = Todo::Node(p.of);
        let ghost b = Todo::After(p, st.at);
    }
    if let Some(0) = p.most {
        proof! { lemma_to_one(of@, s@, t, list, x, x); }
        return Ok(Next::One(rest, st));
    }
    let behind = before(cells, Todo::After(p, st.at), rest, top);
    proof_decl! { let ghost between = cells@; }
    let on = before(cells, Todo::Node(p.of), behind, top);
    proof! {
        lemma_list(between, cells@, rest);
        let then = and_go_on(
            tree_of(of@, p.of as nat),
            s@,
            p.least as nat,
            count_of(p.most),
            p.lazy,
            p.once,
            p.later,
            x.at,
        );
        let all = each(does(of@, s@, a, x), then);
        assert(does(of@, s@, t, x) == if p.least > 0 {
            all
        } else if p.lazy {
            seq![x] + all
        } else {
            all + seq![x]
        });
        lemma_chain(of@, s@, b, list, does(of@, s@, a, x), then);
        lemma_over(of@, s@, a, seq![b] + list, x);
        lemma_over(of@, s@, t, list, x);
        lemma_one(of@, s@, list, x);
        lemma_add(of@, s@, list, seq![x], all);
        lemma_add(of@, s@, list, all, seq![x]);
    }
    if p.least > 0 {
        Ok(Next::One(on, st))
    } else if p.lazy {
        Ok(Next::Two(rest, again(&st), on, st))
    } else {
        Ok(Next::Two(on, again(&st), rest, st))
    }
}

/// What comes behind a pass that started at a place.
#[verus_spec(r =>
    requires
        are_lists(old(cells)@, top),
        starts_in(rest, old(cells)@.len() as int),
        p.of <= top,
    ensures
        is_step(r, of@, s@, old(cells)@, final(cells)@, Todo::After(p, from), rest, state_of(st), top),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
fn go_behind(
    of: &Vec<Node>,
    s: &[char],
    cells: &mut Cells,
    (p, from): (Passes, usize),
    rest: Option<usize>,
    st: Stand,
    top: usize,
) -> Result<Next, Ended> {
    proof_decl! {
        let ghost t = Todo::After(p, from);
        let ghost x = state_of(st);
        let ghost list = list_of(old(cells)@, rest);
    }
    if from < st.at && st.at <= s.len() {
        let next = Passes {
            least: if p.least > 0 { p.least - 1 } else { 0 },
            most: match p.most {
                Some(n) if n > 0 => Some(n - 1),
                n => n,
            },
            later: true,
            ..p
        };
        let on = before(cells, Todo::Pass(next), rest, top);
        proof! {
            assert(does(of@, s@, t, x) == does(of@, s@, Todo::Pass(next), x));
            lemma_over(of@, s@, t, list, x);
            lemma_over(of@, s@, Todo::Pass(next), list, x);
        }
        Ok(Next::One(on, st))
    } else if p.once && p.later {
        proof! { lemma_to_none(of@, s@, t, list, x); }
        Ok(Next::None)
    } else {
        proof! { lemma_to_one(of@, s@, t, list, x, x); }
        Ok(Next::One(rest, st))
    }
}

/// Whether a pattern leads to a state's place from an earlier one or the same.
#[verus_spec(r =>
    requires
        is_followed(of@, a),
    ensures
        match r {
            Ok(r) => r == leads_here(tree_of(of@, a as nat), s@, state_of(*st), from as nat, least as nat),
            Err(why) => is_short(why),
        },
    decreases a, 4nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::too_many_arguments,
        reason = "each is a part of where the matcher stands"
    )
)]
fn looks_behind(
    of: &Vec<Node>,
    s: &[char],
    a: usize,
    st: &Stand,
    from: usize,
    least: usize,
    room: usize,
    budget: &Budget,
) -> Result<bool, Ended> {
    let mut start = from;
    proof_decl! {
        let ghost tree = tree_of(of@, a as nat);
        let ghost all = leads_here(tree, s@, state_of(*st), from as nat, least as nat);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_followed(of@, a),
            tree == tree_of(of@, a as nat),
            all == leads_here(tree, s@, state_of(*st), start as nat, least as nat),
            all == leads_here(tree, s@, state_of(*st), from as nat, least as nat),
        decreases st.at + 1 - start,
    ))]
    while start <= st.at && least <= st.at - start {
        let mut there = again(st);
        there.at = start;
        proof! {
            assert(state_of(there) == State { at: start as nat, groups: state_of(*st).groups });
        }
        let found = search(
            of,
            s,
            Todo::Node(a),
            there,
            Wants::EndsAt(st.at),
            a,
            room,
            budget,
        )?;
        proof! {
            let here = outcomes(tree, s@, State { at: start as nat, groups: state_of(*st).groups });
            assert(state_if(found) == first_of(here, Want::EndsAt(st.at as nat)));
        }
        if found.is_some() {
            return Ok(true);
        }
        if start == usize::MAX {
            return Err(Ended::Lacks(Lacks::Budget));
        }
        start += 1;
    }
    Ok(false)
}

/// A part that is a look or keeps its first outcome only.
#[verus_spec(r =>
    requires
        is_followed(of@, top),
        i <= top,
        are_lists(old(cells)@, top),
        starts_in(rest, old(cells)@.len() as int),
        of@[i as int] is Atomic || of@[i as int] is Ahead || of@[i as int] is Behind || (
            of@[i as int] matches Node::Repeat(_, _, _, How::Possessive, _)),
        room > 0,
    ensures
        is_step(r, of@, s@, old(cells)@, final(cells)@, Todo::Node(i), rest, state_of(st), top),
    decreases top, 0nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::too_many_arguments,
        reason = "each is a part of where the matcher stands"
    )
)]
fn first_only(
    of: &Vec<Node>,
    s: &[char],
    cells: &mut Cells,
    i: usize,
    rest: Option<usize>,
    st: Stand,
    top: usize,
    room: usize,
    budget: &Budget,
) -> Result<Next, Ended> {
    proof_decl! {
        let ghost t = Todo::Node(i);
        let ghost x = state_of(st);
        let ghost list = list_of(old(cells)@, rest);
    }
    proof! { assert(is_behind(of@[i as int], i as nat)); }
    let found = match &of[i] {
        Node::Atomic(a) => search(of, s, Todo::Node(*a), st, Wants::Any, *a, room - 1, budget)?,
        Node::Repeat(a, least, most, _, once) => {
            let p = Passes {
                of: *a,
                least: *least,
                most: *most,
                lazy: false,
                once: *once,
                later: false,
            };
            search(of, s, Todo::Pass(p), st, Wants::Any, *a, room - 1, budget)?
        }
        Node::Ahead(a, negated) => {
            let found = search(
                of,
                s,
                Todo::Node(*a),
                again(&st),
                Wants::Any,
                *a,
                room - 1,
                budget,
            )?;
            match found {
                Some(y) if !*negated => Some(Stand {
                    at: st.at,
                    groups: y.groups,
                }),
                None if *negated => Some(st),
                _ => None,
            }
        }
        Node::Behind(a, negated, least, most) => {
            let from = st.at.saturating_sub(*most);
            let found = looks_behind(of, s, *a, &st, from, *least, room - 1, budget)?;
            if *negated == found { None } else { Some(st) }
        }
        _ => None,
    };
    match found {
        Some(y) => {
            proof! { lemma_to_one(of@, s@, t, list, x, state_of(y)); }
            Ok(Next::One(rest, y))
        }
        None => {
            proof! { lemma_to_none(of@, s@, t, list, x); }
            Ok(Next::None)
        }
    }
}

/// A part made of others that are followed in turn.
#[verus_spec(r =>
    requires
        is_followed(of@, top),
        i <= top,
        are_lists(old(cells)@, top),
        starts_in(rest, old(cells)@.len() as int),
    ensures
        of@[i as int] is Row || of@[i as int] is Either || of@[i as int] is Both || of@[i as int] is Group ==> is_step(
            Ok(r), of@, s@, old(cells)@, final(cells)@, Todo::Node(i), rest, state_of(st), top),
)]
fn parts(
    of: &Vec<Node>,
    s: &[char],
    cells: &mut Cells,
    i: usize,
    rest: Option<usize>,
    st: Stand,
    top: usize,
) -> Next {
    let _ = s;
    proof_decl! {
        let ghost t = Todo::Node(i);
        let ghost x = state_of(st);
        let ghost list = list_of(old(cells)@, rest);
    }
    proof! { assert(is_behind(of@[i as int], i as nat)); }
    match &of[i] {
        Node::Row(a, b) => {
            let (a, b) = (*a, *b);
            let then = before(cells, Todo::Node(b), rest, top);
            let on = before(cells, Todo::Node(a), then, top);
            proof! {
                let then = and_then(tree_of(of@, b as nat), s@);
                lemma_split(of@, s@, t, Todo::Node(a), Todo::Node(b), list, x, then);
            }
            Next::One(on, st)
        }
        Node::Either(a, b) => {
            let (a, b) = (*a, *b);
            let second = before(cells, Todo::Node(b), rest, top);
            proof_decl! { let ghost between = cells@; }
            let first = before(cells, Todo::Node(a), rest, top);
            proof! {
                lemma_list(between, cells@, second);
                let (p, q) = (does(of@, s@, Todo::Node(a), x), does(of@, s@, Todo::Node(b), x));
                lemma_fork(of@, s@, t, p, q, list, x);
                lemma_over(of@, s@, Todo::Node(a), list, x);
                lemma_over(of@, s@, Todo::Node(b), list, x);
            }
            Next::Two(first, again(&st), second, st)
        }
        Node::Group(number, a) => {
            let (number, a) = (*number, *a);
            let Some(number) = number else {
                let on = before(cells, Todo::Node(a), rest, top);
                proof! {
                    lemma_over(of@, s@, t, list, x);
                    lemma_over(of@, s@, Todo::Node(a), list, x);
                }
                return Next::One(on, st);
            };
            let close = before(cells, Todo::Close(number, st.at), rest, top);
            let on = before(cells, Todo::Node(a), close, top);
            proof! {
                let then = and_hold(number as nat, x.at);
                lemma_split(of@, s@, t, Todo::Node(a), Todo::Close(number, st.at), list, x, then);
            }
            Next::One(on, st)
        }
        Node::Both(a, b) => {
            let (a, b) = (*a, *b);
            let from = again(&st);
            proof_decl! { let ghost meets = Todo::Meets(b, from); }
            let then = before(cells, Todo::Meets(b, from), rest, top);
            let on = before(cells, Todo::Node(a), then, top);
            proof! {
                let other = outcomes(tree_of(of@, b as nat), s@, x);
                let then = and_meet(other);
                lemma_split(of@, s@, t, Todo::Node(a), meets, list, x, then);
            }
            Next::One(on, st)
        }
        _ => Next::None,
    }
}

/// A part of the pattern.
#[verus_verify(rlimit(30))]
#[verus_spec(r =>
    requires
        is_followed(of@, top),
        i <= top,
        are_lists(old(cells)@, top),
        starts_in(rest, old(cells)@.len() as int),
        room > 0,
    ensures
        is_step(r, of@, s@, old(cells)@, final(cells)@, Todo::Node(i), rest, state_of(st), top),
    decreases top, 1nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::too_many_arguments,
        reason = "each is a part of where the matcher stands"
    )
)]
fn node(
    of: &Vec<Node>,
    s: &[char],
    cells: &mut Cells,
    i: usize,
    rest: Option<usize>,
    st: Stand,
    top: usize,
    room: usize,
    budget: &Budget,
) -> Result<Next, Ended> {
    proof_decl! {
        let ghost t = Todo::Node(i);
        let ghost x = state_of(st);
        let ghost list = list_of(old(cells)@, rest);
    }
    proof! { assert(is_behind(of@[i as int], i as nat)); }
    let here = match &of[i] {
        Node::Empty => true,
        Node::At(place) => is_at(*place, s, st.at),
        Node::One(parts, negated) => {
            if st.at < s.len() && is_taken(parts, *negated, s[st.at]) {
                let there = Stand {
                    at: st.at + 1,
                    groups: st.groups,
                };
                proof! { lemma_to_one(of@, s@, t, list, x, state_of(there)); }
                return Ok(Next::One(rest, there));
            }
            false
        }
        Node::Back(number, case) => {
            if *number > 0 && *number <= st.groups.len() {
                if let Some(held) = st.groups[*number - 1] {
                    if let Some(end) = end_of_same(s, *case, held, st.at) {
                        let there = Stand {
                            at: end,
                            groups: st.groups,
                        };
                        proof! { lemma_to_one(of@, s@, t, list, x, state_of(there)); }
                        return Ok(Next::One(rest, there));
                    }
                }
            }
            false
        }
        Node::Row(..) | Node::Either(..) | Node::Both(..) | Node::Group(..) => {
            return Ok(parts(of, s, cells, i, rest, st, top));
        }
        Node::Repeat(a, least, most, how, once) => {
            if matches!(how, How::Possessive) {
                return first_only(of, s, cells, i, rest, st, top, room, budget);
            }
            let p = Passes {
                of: *a,
                least: *least,
                most: *most,
                lazy: matches!(how, How::Lazy),
                once: *once,
                later: false,
            };
            let on = before(cells, Todo::Pass(p), rest, top);
            proof! {
                lemma_over(of@, s@, t, list, x);
                lemma_over(of@, s@, Todo::Pass(p), list, x);
            }
            return Ok(Next::One(on, st));
        }
        Node::Atomic(_) | Node::Ahead(..) | Node::Behind(..) => {
            return first_only(of, s, cells, i, rest, st, top, room, budget);
        }
        Node::Not(a) => {
            let on = before(cells, Todo::Elsewhere(*a, st.at), rest, top);
            proof! {
                lemma_over(of@, s@, t, list, x);
                lemma_over(of@, s@, Todo::Elsewhere(*a, st.at), list, x);
            }
            return Ok(Next::One(on, st));
        }
        Node::Number(low, high, wide) => {
            let on = before(cells, Todo::Numbers(*low, *high, *wide, 1), rest, top);
            proof! {
                lemma_over(of@, s@, t, list, x);
                lemma_over(of@, s@, Todo::Numbers(*low, *high, *wide, 1), list, x);
            }
            return Ok(Next::One(on, st));
        }
    };
    if here {
        proof! { lemma_to_one(of@, s@, t, list, x, x); }
        Ok(Next::One(rest, st))
    } else {
        proof! { lemma_to_none(of@, s@, t, list, x); }
        Ok(Next::None)
    }
}

/// The places from one on where a part does not lead.
#[verus_spec(r =>
    requires
        is_followed(of@, top),
        a < top,
        are_lists(old(cells)@, top),
        starts_in(rest, old(cells)@.len() as int),
        room > 0,
    ensures
        is_step(r, of@, s@, old(cells)@, final(cells)@, Todo::Elsewhere(a, to), rest, state_of(st), top),
    decreases top, 1nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::too_many_arguments,
        reason = "each is a part of where the matcher stands"
    )
)]
fn go_elsewhere(
    of: &Vec<Node>,
    s: &[char],
    cells: &mut Cells,
    (a, to): (usize, usize),
    rest: Option<usize>,
    st: Stand,
    top: usize,
    room: usize,
    budget: &Budget,
) -> Result<Next, Ended> {
    proof_decl! {
        let ghost t = Todo::Elsewhere(a, to);
        let ghost x = state_of(st);
        let ghost list = list_of(old(cells)@, rest);
    }
    if to > s.len() {
        proof! { lemma_to_none(of@, s@, t, list, x); }
        return Ok(Next::None);
    }
    if to == usize::MAX {
        return Err(Ended::Lacks(Lacks::Budget));
    }
    let found = search(
        of,
        s,
        Todo::Node(a),
        again(&st),
        Wants::EndsAt(to),
        a,
        room - 1,
        budget,
    )?;
    let more = before(cells, Todo::Elsewhere(a, to + 1), rest, top);
    let there = Stand {
        at: to,
        ..again(&st)
    };
    proof! {
        let next = Todo::Elsewhere(a, (to + 1) as usize);
        let here = if found is None { seq![state_of(there)] } else { Seq::empty() };
        assert(does(of@, s@, t, x) == here + does(of@, s@, next, x));
        lemma_fork(of@, s@, t, here, does(of@, s@, next, x), list, x);
        lemma_over(of@, s@, next, list, x);
        lemma_one(of@, s@, list, state_of(there));
    }
    if found.is_some() {
        proof! {
            assert(Seq::<State>::empty() + over(of@, s@, list_of(cells@, more), x)
                =~= over(of@, s@, list_of(cells@, more), x));
        }
        return Ok(Next::One(more, st));
    }
    Ok(Next::Two(rest, there, more, st))
}

/// What is to do first in a list that is not empty.
#[verus_spec(r =>
    requires
        is_followed(of@, top),
        are_lists(old(cells)@, top),
        k < old(cells)@.len(),
        room > 0,
    ensures
        is_step(
            r,
            of@,
            s@,
            old(cells)@,
            final(cells)@,
            old(cells)@[k as int].0,
            old(cells)@[k as int].1,
            state_of(st),
            top,
        ),
    decreases top, 2nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::too_many_arguments,
        reason = "each is a part of where the matcher stands"
    )
)]
fn step(
    of: &Vec<Node>,
    s: &[char],
    cells: &mut Cells,
    k: usize,
    st: Stand,
    top: usize,
    room: usize,
    budget: &Budget,
) -> Result<Next, Ended> {
    let rest = cells[k].1;
    proof_decl! {
        let ghost t = cells@[k as int].0;
        let ghost x = state_of(st);
        let ghost list = list_of(old(cells)@, rest);
    }
    match &cells[k].0 {
        Todo::Node(i) => {
            let i = *i;
            node(of, s, cells, i, rest, st, top, room, budget)
        }
        Todo::Pass(p) => {
            let p = *p;
            go_on(of, s, cells, p, rest, st, top)
        }
        Todo::After(p, from) => {
            let at = (*p, *from);
            go_behind(of, s, cells, at, rest, st, top)
        }
        Todo::Elsewhere(a, to) => {
            let at = (*a, *to);
            go_elsewhere(of, s, cells, at, rest, st, top, room, budget)
        }
        Todo::Numbers(low, high, wide, many) => {
            let what = (*low, *high, *wide, *many);
            number(of, s, cells, what, rest, st, top, budget)
        }
        Todo::Close(n, from) => {
            let mut there = again(&st);
            if *n > 0 && *n <= there.groups.len() {
                there.groups.set(*n - 1, Some((*from, there.at)));
            }
            proof! {
                assert(state_of(there).groups =~= holding(x, *n as nat, *from as nat).groups);
                lemma_to_one(of@, s@, t, list, x, state_of(there));
            }
            Ok(Next::One(rest, there))
        }
        Todo::Meets(a, from) => {
            let from = again(from);
            let a = *a;
            let found = search(
                of,
                s,
                Todo::Node(a),
                from,
                Wants::EndsAt(st.at),
                a,
                room - 1,
                budget,
            )?;
            if found.is_none() {
                proof! { lemma_to_none(of@, s@, t, list, x); }
                return Ok(Next::None);
            }
            proof! { lemma_to_one(of@, s@, t, list, x, x); }
            Ok(Next::One(rest, st))
        }
    }
}

/// The first wanted outcome of something to do.
#[verus_verify(rlimit(30))]
#[verus_spec(r =>
    requires
        is_followed(of@, top),
        is_within(todo, top),
    ensures
        match r {
            Ok(r) => state_if(r) == first_of(does(of@, s@, todo, state_of(st)), want_of(want)),
            Err(why) => is_short(why),
        },
    decreases top, 3nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::too_many_arguments,
        reason = "each is a part of where the matcher stands"
    )
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "one arm for each kind of part")
)]
pub(crate) fn search(
    of: &Vec<Node>,
    s: &[char],
    todo: Todo,
    st: Stand,
    want: Wants,
    top: usize,
    room: usize,
    budget: &Budget,
) -> Result<Option<Stand>, Ended> {
    if room == 0 {
        return Err(Ended::Lacks(Lacks::Depth));
    }
    let held = budget.held();
    let size = 128u64.saturating_add((st.groups.len() as u64).saturating_mul(24));
    let mut counted: usize = 0;
    let mut cells: Cells = Vec::new();
    proof_decl! {
        let ghost all = does(of@, s@, todo, state_of(st));
        let ghost start = state_of(st);
        let ghost asked = todo;
        let ghost w = want_of(want);
    }
    let first = before(&mut cells, todo, None, top);
    let mark = cells.len();
    let mut entries: Vec<Entry> = Vec::new();
    entries.push(Entry {
        todo: first,
        state: st,
        mark,
    });
    proof! {
        assert(entries@.drop_last() =~= Seq::empty());
        assert(seq![asked] + Seq::<Todo>::empty() =~= list_of(cells@, first));
        lemma_over(of@, s@, asked, Seq::empty(), start);
        lemma_only_ends(of@, s@, all);
        assert(all_over(of@, s@, cells@, entries@.drop_last()) =~= Seq::empty());
        assert(all_over(of@, s@, cells@, entries@) =~= all);
    }
    let mut left = u64::MAX;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_followed(of@, top),
            are_lists(cells@, top),
            are_entries(entries@, cells@.len() as int),
            room > 0,
            w == want_of(want),
            all == does(of@, s@, todo, state_of(st)),
            first_of(all, w) == first_of(all_over(of@, s@, cells@, entries@), w),
        decreases left,
    ))]
    while left > 0 {
        left -= 1;
        // Eight of these take no longer than one step of a plan or a term. The
        // first is one of those that count.
        if left % 8 == 6 {
            budget.spend(1)?;
        }
        if cells.len() > counted {
            budget.hold(size.saturating_mul(CHUNK as u64))?;
            counted = counted.saturating_add(CHUNK);
        }
        proof_decl! {
            let ghost was = entries@;
            let ghost had = cells@;
        }
        let Some(entry) = entries.pop() else {
            proof! { assert(all_over(of@, s@, had, was) == Seq::<State>::empty()); }
            budget.leave(held)?;
            return Ok(None);
        };
        proof! {
            assert(was.drop_last() =~= entries@);
            assert(was.last() == entry);
            assert forall|i: int| 0 <= i < entries@.len() implies #[trigger] entries@[i] == was[i] by {}
        }
        // Nothing that is still to be tried knows a cell behind this.
        cells.truncate(entry.mark);
        proof_decl! {
            let ghost kept = cells@;
            let ghost rest = all_over(of@, s@, kept, entries@);
            let ghost here = over(of@, s@, list_of(kept, entry.todo), state_of(entry.state));
        }
        proof! {
            assert(kept.is_prefix_of(had));
            assert forall|i: int| 0 <= i < entries@.len() implies starts_in(
                (#[trigger] entries@[i]).todo,
                kept.len() as int,
            ) by {
                assert(was[i].mark <= was[was.len() - 1].mark);
            }
            lemma_all_over(of@, s@, kept, had, entries@);
            lemma_list(kept, had, entry.todo);
            assert(all_over(of@, s@, had, was) == here + rest);
            lemma_first(here, rest, w);
            assert(first_of(Seq::<State>::empty(), w) is None);
        }
        let Some(k) = entry.todo else {
            proof! {
                assert(here == seq![state_of(entry.state)]);
                assert(here.skip(1) =~= Seq::empty());
            }
            if is_wanted(want, &entry.state) {
                budget.leave(held)?;
                return Ok(Some(entry.state));
            }
            proof! {
                assert(first_of(here, w) == first_of(here.skip(1), w));
                assert(first_of(all, w) == first_of(rest, w));
            }
            continue;
        };
        proof! {
            assert(list_of(kept, entry.todo) =~= seq![kept[k as int].0] + list_of(kept, kept[k as int].1));
        }
        let next = step(of, s, &mut cells, k, entry.state, top, room, budget)?;
        let mark = cells.len();
        proof_decl! { let ghost others = entries@; }
        proof! {
            lemma_all_over(of@, s@, kept, cells@, others);
            assert(all_over(of@, s@, cells@, others) == rest);
        }
        match next {
            Next::None => {
                proof! {
                    assert(here =~= Seq::empty());
                    assert(first_of(all, w) == first_of(rest, w));
                }
            }
            Next::One(todo, state) => {
                entries.push(Entry { todo, state, mark });
                proof! {
                    assert(entries@.drop_last() =~= others);
                    assert(all_over(of@, s@, cells@, entries@) == here + rest);
                }
            }
            Next::Two(todo, state, second, other) => {
                proof_decl! {
                    let ghost a = over(of@, s@, list_of(cells@, todo), state_of(state));
                    let ghost b = over(of@, s@, list_of(cells@, second), state_of(other));
                }
                entries.push(Entry {
                    todo: second,
                    state: other,
                    mark,
                });
                proof_decl! { let ghost between = entries@; }
                proof! {
                    assert(entries@.drop_last() =~= others);
                    assert(all_over(of@, s@, cells@, between) == b + rest);
                }
                entries.push(Entry { todo, state, mark });
                proof! {
                    assert(entries@.drop_last() =~= between);
                    assert(a + (b + rest) =~= (a + b) + rest);
                    assert(here =~= a + b);
                    assert(all_over(of@, s@, cells@, entries@) == here + rest);
                }
            }
        }
    }
    Err(Ended::Lacks(Lacks::Budget))
}
