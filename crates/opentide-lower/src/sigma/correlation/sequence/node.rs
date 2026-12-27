//! How the `sequence` of a correlation is read from what is written: `sequence.rs`.
//!
//! Only ghost code.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, each};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::module as means;
use opentide_semantics::text::decimal;
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::{Dir, Edge, ListKey, MissingKey, PickKind, StepTies, Word};
use opentide_sigma::rule::Word as Named;
use vstd::prelude::*;

use super::super::super::correlated::{choice, in_order, on_a_grid, span, within};
use super::super::Whole;
use super::super::grid::Grid;
use super::super::says::by_column;
use super::frame::step_frame;
use crate::form::{Choice, Order, Plan, Step, Term, Value as _};
use crate::made::nodes::{
    is_node, lemma_order, lemma_order_key, lemma_sequence_says, lemma_step_says,
    says_step, steps_say,
};
use crate::made::{Reads as _, lemma_under, open_json, says_plan, says_term, terms_say};

verus! {

// ---- what is written, and how it is read ----
/// The names of some words.
pub open spec fn texts_of(words: Seq<&Named>) -> Seq<Text> {
    words.map_values(|w: &Named| w.text@)
}

/// A column's term.
pub open spec fn field(name: Text) -> means::Term {
    means::Term::Field(name, None)
}

/// What the terms of a step's key are read as: the columns of the keys and the time frame.
pub open spec fn key_of_step(names: Seq<Text>, time: Text, g: Grid) -> Seq<means::Term> {
    names.map_values(|f: Text| field(by_column(f))).push(step_frame(time, g))
}

/// What the step of the rule at place `n` is read as.
pub open spec fn is_step(
    s: means::Step,
    n: int,
    input: Plan,
    names: Seq<Text>,
    time: Text,
    g: Grid,
) -> bool {
    &&& s.name == decimal((n + 1) as nat)
    &&& says_plan(input.formal(), *s.input)
    &&& s.by == key_of_step(names, time, g)
    &&& s.condition is None
    &&& s.times == means::Choice::Set(1nat)
    &&& s.within is None
    &&& s.edge is None
    &&& !s.forbid
    &&& s.ties is None
}

/// The column that the map over a correlation's sequence reads for its mark at `j`.
pub open spec fn source(names: Seq<Text>, j: int) -> Text {
    if j < names.len() {
        "1."@ + by_column(names[j])
    } else if j == names.len() {
        "first"@
    } else {
        "last"@
    }
}

/// The column that it sets there.
pub open spec fn target(names: Seq<Text>, j: int) -> Text {
    if j < names.len() {
        by_column(names[j])
    } else if j == names.len() {
        "sigma::first"@
    } else {
        "sigma::last"@
    }
}

/// Whether a column that is set is the mark at `j`.
pub open spec fn is_mark(set: (String, Term), j: int, names: Seq<Text>) -> bool {
    &&& set.0@ == target(names, j)
    &&& forall|x: means::Term| #[trigger]
        says_term(set.1.formal(), x) ==> x == field(source(names, j))
}

/// One of some words that the product in this environment names.
pub open spec fn open_of<T>(name: Text, of: Seq<T>) -> means::Choice<T> {
    means::Choice::Open(means::Open { id: "sigma:"@ + name, candidates: Some(of) })
}

/// Whether an option that is written is read as nothing but `c`.
pub open spec fn reads_only<T: Word>(j: formal::Json, c: means::Choice<T>) -> bool {
    form::option::<T>(j) matches Some(d) ==> d == c
}

/// What a missing part of a key does: with no `group-by` there is none that may miss.
pub open spec fn missing_as(keyed: bool) -> means::Choice<MissingKey> {
    if keyed {
        open_of("missing_key"@, seq![MissingKey::Drop, MissingKey::Same])
    } else {
        means::Choice::Set(MissingKey::Same)
    }
}

/// The limit of the `sequence` as it is read: the `timespan`, and where the grid is one of months,
/// whose parts can be longer than that, the longest time where time frames lie on it.
pub open spec fn reach(span: int, g: Grid) -> means::Choice<int> {
    match g {
        Grid::Length(_) => means::Choice::Set(span),
        Grid::Months(_) => open_of("time_frame"@, seq![span, i64::MAX as int]),
    }
}

/// The one of them that the product has.
pub open spec fn far(e: Env, span: int, g: Grid) -> int {
    if g is Months && on_a_grid(e) {
        i64::MAX as int
    } else {
        span
    }
}

/// And that is what is taken of it.
pub proof fn lemma_reach(e: Env, span: int, g: Grid)
    ensures
        opentide_semantics::env::taken(e, reach(span, g)) == far(e, span, g),
{
}

/// Whether a draft is of the `sequence` that a correlation looks for events with.
pub open spec fn is_looked_for(
    p: means::Plan,
    steps: Seq<Step>,
    time: Text,
    within: int,
    g: Grid,
    keyed: bool,
    ordered: bool,
) -> bool {
    p matches means::Plan::Sequence {
        steps: of,
        order,
        in_order,
        reuse,
        ties,
        within: longest,
        edge,
        until,
        settled,
        pick,
        missing,
        list,
    } && {
        &&& of.len() == steps.len()
        &&& forall|i: int| 0 <= i < of.len() ==> says_step(steps[i].formal(), #[trigger] of[i])
        &&& order matches means::Choice::Set(keys) && keys.len() == 1 && keys[0].by == field(time)
            && keys[0].dir == means::Choice::Set(Dir::Asc)
        &&& in_order == means::Choice::Set(ordered)
        &&& reuse == if ordered {
            open_of("same_event"@, seq![false, true])
        } else {
            means::Choice::Set(true)
        }
        &&& ties == if ordered {
            open_of("same_time"@, seq![StepTies::Apart, StepTies::Together])
        } else {
            means::Choice::Set(StepTies::Together)
        }
        &&& longest == Some(reach(within, g))
        &&& edge == Some(open_of("edge"@, seq![Edge::Stays, Edge::Splits]))
        &&& until is None
        &&& settled is None
        &&& pick == means::Choice::Set(PickKind::Every)
        &&& missing == Some(missing_as(keyed))
        &&& list == means::Choice::Set(ListKey::Whole)
    }
}

/// A step is read as the step of its rule.
pub proof fn lemma_step(
    step: Step,
    name: Text,
    input: Plan,
    terms: Seq<Term>,
    names: Seq<Text>,
    time: Text,
    longest: Grid,
    n: int,
    s: means::Step,
)
    requires
        step.formal() == formal::Json::Object(
            seq![
                ("name"@, formal::Json::Str(name)),
                ("input"@, input.formal()),
                ("by"@, crate::made::each(terms)),
            ],
        ),
        name == decimal((n + 1) as nat),
        terms.len() == names.len() + 1,
        forall|j: int, x: means::Term|
            0 <= j < names.len() && #[trigger] says_term(terms[j].formal(), x) ==> x == field(
                by_column(names[j]),
            ),
        super::frame::is_term(terms[names.len() as int].formal(), step_frame(time, longest)),
        says_step(step.formal(), s),
    ensures
        is_step(s, n, input, names, time, longest),
{
    reveal_strlit("name");
    reveal_strlit("input");
    reveal_strlit("by");
    reveal_strlit("where");
    reveal_strlit("times");
    reveal_strlit("within");
    reveal_strlit("edge");
    reveal_strlit("forbid");
    reveal_strlit("ties");
    let j = step.formal();
    let of = j->Object_0;
    lemma_step_says(j, s);
    lemma_under(of, "name"@, 0);
    lemma_under(of, "input"@, 1);
    lemma_under(of, "by"@, 2);
    lemma_under(of, "where"@, -1);
    lemma_under(of, "times"@, -1);
    lemma_under(of, "within"@, -1);
    lemma_under(of, "edge"@, -1);
    lemma_under(of, "forbid"@, -1);
    lemma_under(of, "ties"@, -1);
    assert(get(j, "name"@) == member(of, "name"@));
    assert(get(j, "input"@) == member(of, "input"@));
    assert(get(j, "by"@) == member(of, "by"@));
    assert(get(j, "where"@) == member(of, "where"@));
    assert(get(j, "times"@) == member(of, "times"@));
    assert(get(j, "within"@) == member(of, "within"@));
    assert(get(j, "edge"@) == member(of, "edge"@));
    assert(get(j, "forbid"@) == member(of, "forbid"@));
    assert(get(j, "ties"@) == member(of, "ties"@));
    let all = crate::made::each(terms)->List_0;
    assert(terms_say(crate::made::each(terms), s.by));
    let keys = key_of_step(names, time, longest);
    assert(s.by =~= keys) by {
        assert forall|i: int| 0 <= i < s.by.len() implies #[trigger] s.by[i] == keys[i] by {
            assert(all[i] == terms[i].formal());
            assert(says_term(all[i], s.by[i]));
        }
    }
}

/// A word that is written is read as that word.
pub proof fn lemma_reads_set<T: crate::made::Reads>(v: T)
    ensures
        reads_only::<T>(v.formal(), means::Choice::Set(v)),
{
    v.lemma_reads();
}

/// Two words of which nobody says which are read as those.
pub proof fn lemma_reads_open<T: crate::made::Reads>(
    why: crate::form::Unknown,
    name: Text,
    a: T,
    b: T,
)
    requires
        why.name() == "sigma:"@ + name,
    ensures
        reads_only::<T>(
            open_json(why, formal::Json::List(seq![a.formal(), b.formal()])),
            open_of(name, seq![a, b]),
        ),
{
    let j = open_json(why, formal::Json::List(seq![a.formal(), b.formal()]));
    assert(crate::made::each(seq![a, b])->List_0 =~= seq![a.formal(), b.formal()]);
    if let Some(d) = form::option::<T>(j) {
        crate::made::lemma_several(why, seq![a, b], d);
    }
}

/// `true` and `false` are read as themselves.
proof fn lemma_bool_word(b: bool)
    ensures
        form::word_of::<bool>(formal::Json::Bool(b)) == Some(b),
{
    let j = formal::Json::Bool(b);
    assert(opentide_semantics::json::value_of(j) == Value::Bool(b));
    assert(b.word() == Value::Bool(b));
    let w = choose|w: bool| #[trigger] w.word() == opentide_semantics::json::value_of(j);
    assert(w.word() == Value::Bool(w));
}

/// `in_order` and `reuse` as they are written.
pub proof fn lemma_reads_bool(b: bool)
    ensures
        reads_only::<bool>(b.formal(), means::Choice::Set(b)),
{
    lemma_bool_word(b);
    reveal(form::choice);
}

/// And as one of the two, which nobody says.
pub proof fn lemma_reads_either(why: crate::form::Unknown, name: Text)
    requires
        why.name() == "sigma:"@ + name,
    ensures
        reads_only::<bool>(
            open_json(why, formal::Json::List(seq![false.formal(), true.formal()])),
            open_of(name, seq![false, true]),
        ),
{
    reveal_strlit("any");
    reveal_strlit("open");
    reveal_strlit("id");
    reveal_strlit("reason");
    reveal_strlit("example");
    let j = open_json(why, formal::Json::List(seq![false.formal(), true.formal()]));
    crate::made::lemma_absent(j->Object_0);
    crate::made::lemma_there(j->Object_0, 0);
    crate::made::lemma_there(j->Object_0, 1);
    crate::made::lemma_there(j->Object_0, 2);
    lemma_bool_word(false);
    lemma_bool_word(true);
    let parts = seq![formal::Json::Bool(false), formal::Json::Bool(true)];
    if let Some(d) = form::option::<bool>(j) {
        let read = |v: formal::Json| form::word_of::<bool>(v);
        let open = d->Open_0;
        let all = open.candidates->0;
        assert(all =~= parts.map_values(|v: formal::Json| read(v)->0));
        assert(all =~= seq![false, true]);
    }
}

/// Whether a node has these under its names, and no others of those a `sequence` reads.
pub open spec fn has_members(
    j: formal::Json,
    of: Seq<formal::Json>,
    missing: Option<formal::Json>,
    in_order: Option<formal::Json>,
    reuse: Option<formal::Json>,
) -> bool {
    &&& j is Object
    &&& of.len() == 6
    &&& get(j, "node"@) == Some(formal::Json::Str("sequence"@))
    &&& get(j, "steps"@) == Some(of[0])
    &&& get(j, "order"@) == Some(of[1])
    &&& get(j, "ties"@) == Some(of[2])
    &&& get(j, "pick"@) == Some(of[3])
    &&& get(j, "within"@) == Some(of[4])
    &&& get(j, "edge"@) == Some(of[5])
    &&& get(j, "missing_key"@) == missing
    &&& get(j, "in_order"@) == in_order
    &&& get(j, "reuse"@) == reuse
    &&& get(j, "until"@) is None
    &&& get(j, "settled"@) is None
    &&& get(j, "list_key"@) is None
}

/// The names of a `sequence`, told apart.
proof fn lemma_names()
    ensures
        ({
            let all = seq![
                "node"@,
                "steps"@,
                "order"@,
                "ties"@,
                "pick"@,
                "within"@,
                "edge"@,
                "missing_key"@,
                "in_order"@,
                "reuse"@,
                "until"@,
                "settled"@,
                "list_key"@,
            ];
            all.no_duplicates()
        }),
{
    reveal_strlit("node");
    reveal_strlit("steps");
    reveal_strlit("order");
    reveal_strlit("ties");
    reveal_strlit("pick");
    reveal_strlit("within");
    reveal_strlit("edge");
    reveal_strlit("missing_key");
    reveal_strlit("in_order");
    reveal_strlit("reuse");
    reveal_strlit("until");
    reveal_strlit("settled");
    reveal_strlit("list_key");
    assert("node"@[0] == 'n');
    assert("ties"@[0] == 't');
    assert("pick"@[0] == 'p');
    assert("edge"@[0] == 'e');
    assert("steps"@[0] == 's' && "order"@[0] == 'o' && "reuse"@[0] == 'r' && "until"@[0] == 'u');
    assert("within"@[0] == 'w');
    assert("settled"@[0] == 's' && "in_order"@[0] == 'i' && "list_key"@[0] == 'l');
    assert("missing_key"@[0] == 'm');
}

/// What a `sequence` node has as it is made, before what is put in it.
pub proof fn lemma_first_members(
    j: formal::Json,
    of: Seq<formal::Json>,
    missing: Option<formal::Json>,
)
    requires
        of.len() == 6,
        is_node(
            j,
            "sequence"@,
            seq![("steps"@, of[0]), ("order"@, of[1]), ("ties"@, of[2]), ("pick"@, of[3])] + seq![
                ("within"@, of[4]),
                ("edge"@, of[5]),
            ] + match missing {
                Some(m) => seq![("missing_key"@, m)],
                None => Seq::empty(),
            },
        ),
    ensures
        has_members(j, of, missing, None, None),
{
    lemma_names();
    let base = seq![
        ("node"@, formal::Json::Str("sequence"@)),
        ("steps"@, of[0]),
        ("order"@, of[1]),
        ("ties"@, of[2]),
        ("pick"@, of[3]),
        ("within"@, of[4]),
        ("edge"@, of[5]),
    ];
    let all = match missing {
        Some(m) => base.push(("missing_key"@, m)),
        None => base,
    };
    let rest = seq![("steps"@, of[0]), ("order"@, of[1]), ("ties"@, of[2]), ("pick"@, of[3])]
        + seq![("within"@, of[4]), ("edge"@, of[5])] + match missing {
        Some(m) => seq![("missing_key"@, m)],
        None => Seq::empty(),
    };
    assert(seq![("node"@, formal::Json::Str("sequence"@))] + rest =~= all);
    assert forall|k: Text| #[trigger] get(j, k) == member(all, k) by {}
    let names = seq![
        "node"@,
        "steps"@,
        "order"@,
        "ties"@,
        "pick"@,
        "within"@,
        "edge"@,
        "missing_key"@,
        "in_order"@,
        "reuse"@,
        "until"@,
        "settled"@,
        "list_key"@,
    ];
    assert forall|i: int, k: int| 0 <= i < all.len() && 0 <= k < names.len() && i != k implies (
    #[trigger] all[i]).0 != #[trigger] names[k] by {
        assert(all[i].0 == names[i]);
    }
    assert forall|k: int| 0 <= k < names.len() implies member(all, #[trigger] names[k]) == (if k
        < all.len() {
        Some(all[k].1)
    } else {
        None
    }) by {
        if k < all.len() {
            assert(all[k].0 == names[k]);
            lemma_under(all, names[k], k);
        } else {
            lemma_under(all, names[k], -1);
        }
    }
    assert(member(all, names[0]) == Some(all[0].1));
    assert(member(all, names[1]) == Some(all[1].1));
    assert(member(all, names[2]) == Some(all[2].1));
    assert(member(all, names[3]) == Some(all[3].1));
    assert(member(all, names[4]) == Some(all[4].1));
    assert(member(all, names[5]) == Some(all[5].1));
    assert(member(all, names[6]) == Some(all[6].1));
    assert(member(all, names[7]) == missing);
    assert(member(all, names[8]) is None);
    assert(member(all, names[9]) is None);
    assert(member(all, names[10]) is None);
    assert(member(all, names[11]) is None);
    assert(member(all, names[12]) is None);
}

/// With `reuse` put in.
pub proof fn lemma_put_reuse(
    j: formal::Json,
    r: formal::Json,
    v: formal::Json,
    of: Seq<formal::Json>,
    missing: Option<formal::Json>,
    in_order: Option<formal::Json>,
)
    requires
        has_members(j, of, missing, in_order, None),
        crate::made::put_in(j, "reuse"@, v, r),
    ensures
        has_members(r, of, missing, in_order, Some(v)),
{
    lemma_names();
    let names = seq![
        "node"@,
        "steps"@,
        "order"@,
        "ties"@,
        "pick"@,
        "within"@,
        "edge"@,
        "missing_key"@,
        "in_order"@,
        "reuse"@,
        "until"@,
        "settled"@,
        "list_key"@,
    ];
    assert forall|k: int| 0 <= k < names.len() && k != 9 implies #[trigger] get(r, names[k]) == get(
        j,
        names[k],
    ) by {
        assert(names[k] != names[9]);
    }
    assert(get(r, names[0]) == get(j, names[0]));
    assert(get(r, names[1]) == get(j, names[1]));
    assert(get(r, names[2]) == get(j, names[2]));
    assert(get(r, names[3]) == get(j, names[3]));
    assert(get(r, names[4]) == get(j, names[4]));
    assert(get(r, names[5]) == get(j, names[5]));
    assert(get(r, names[6]) == get(j, names[6]));
    assert(get(r, names[7]) == get(j, names[7]));
    assert(get(r, names[8]) == get(j, names[8]));
    assert(get(r, names[10]) == get(j, names[10]));
    assert(get(r, names[11]) == get(j, names[11]));
    assert(get(r, names[12]) == get(j, names[12]));
}

/// With `in_order` put in.
pub proof fn lemma_put_in_order(
    j: formal::Json,
    r: formal::Json,
    v: formal::Json,
    of: Seq<formal::Json>,
    missing: Option<formal::Json>,
)
    requires
        has_members(j, of, missing, None, None),
        crate::made::put_in(j, "in_order"@, v, r),
    ensures
        has_members(r, of, missing, Some(v), None),
{
    lemma_names();
    let names = seq![
        "node"@,
        "steps"@,
        "order"@,
        "ties"@,
        "pick"@,
        "within"@,
        "edge"@,
        "missing_key"@,
        "in_order"@,
        "reuse"@,
        "until"@,
        "settled"@,
        "list_key"@,
    ];
    assert forall|k: int| 0 <= k < names.len() && k != 8 implies #[trigger] get(r, names[k]) == get(
        j,
        names[k],
    ) by {
        assert(names[k] != names[8]);
    }
    assert(get(r, names[0]) == get(j, names[0]));
    assert(get(r, names[1]) == get(j, names[1]));
    assert(get(r, names[2]) == get(j, names[2]));
    assert(get(r, names[3]) == get(j, names[3]));
    assert(get(r, names[4]) == get(j, names[4]));
    assert(get(r, names[5]) == get(j, names[5]));
    assert(get(r, names[6]) == get(j, names[6]));
    assert(get(r, names[7]) == get(j, names[7]));
    assert(get(r, names[9]) == get(j, names[9]));
    assert(get(r, names[10]) == get(j, names[10]));
    assert(get(r, names[11]) == get(j, names[11]));
    assert(get(r, names[12]) == get(j, names[12]));
}

/// The node that is made is read as the `sequence` of its steps.
pub proof fn lemma_looked_for(
    j: formal::Json,
    p: means::Plan,
    steps: Seq<Step>,
    order: Order,
    longest: formal::Json,
    span: int,
    g: Grid,
    of: Seq<formal::Json>,
    missing: Option<formal::Json>,
    in_order: Option<formal::Json>,
    reuse: formal::Json,
    time: Text,
    keyed: bool,
    ordered: bool,
)
    requires
        says_plan(j, p),
        has_members(j, of, missing, in_order, Some(reuse)),
        of[0] == crate::made::each(steps),
        of[1] == order.formal(),
        of[4] == longest,
        !(longest is Null),
        forall|c: means::Choice<int>| #[trigger] form::lasting(longest) == Some(c) ==> c == reach(
            span,
            g,
        ),
        order.0@.len() == 1,
        forall|x: means::Term| #[trigger] says_term(order.0@[0].0.formal(), x) ==> x == field(time),
        order.0@[0].1.formal() == Dir::Asc.formal(),
        reads_only::<StepTies>(
            of[2],
            if ordered {
                open_of("same_time"@, seq![StepTies::Apart, StepTies::Together])
            } else {
                means::Choice::Set(StepTies::Together)
            },
        ),
        reads_only::<PickKind>(of[3], means::Choice::Set(PickKind::Every)),
        reads_only::<Edge>(of[5], open_of("edge"@, seq![Edge::Stays, Edge::Splits])),
        missing matches Some(m) && reads_only::<MissingKey>(m, missing_as(keyed)),
        match in_order {
            Some(v) => !ordered && reads_only::<bool>(v, means::Choice::Set(false)),
            None => ordered,
        },
        reads_only::<bool>(
            reuse,
            if ordered {
                open_of("same_event"@, seq![false, true])
            } else {
                means::Choice::Set(true)
            },
        ),
    ensures
        is_looked_for(p, steps, time, span, g, keyed, ordered),
{
    lemma_sequence_says(j, p);
    if let means::Plan::Sequence { steps: made, order: by, within: limit, .. } = p {
        assert(steps_say(of[0], made));
        let all = of[0]->List_0;
        assert forall|i: int| 0 <= i < made.len() implies says_step(
            steps[i].formal(),
            #[trigger] made[i],
        ) by {
            assert(all[i] == steps[i].formal());
        }
        lemma_order(order, by);
        let keys = by->Set_0;
        lemma_order_key(order.0@[0], keys[0]);
        Dir::Asc.lemma_reads();
        assert(form::lasting(longest) == Some(limit->0));
        assert(!(of[4] is Null));
    }
}

} // verus!
