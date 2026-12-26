//! What the proof of a whole file needs beside the code: that what is said of the plans with names
//! stays so when more are named, how the nodes that join them are read, and that one more plan
//! keeps them all what their rules find.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::json as formal;
use opentide_semantics::module as means;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::super::book::{
    Named, all_documents, are_lowered, are_mains, are_raised, asks_every_event, asks_over,
    correlation_at, find_from, generates, is_a_question, is_book, is_called, is_lowered, is_of,
    is_part, reads_all, rules_of, stand_for, stands_for, without_a_rule,
};
use super::super::correlated::has_meaning;
use super::super::correlation::says::{correlates, finds};
use super::super::detection::{joins, together};
use super::{Rules, all_lowered, may_name, named_of};
use crate::form::{Boxed, Plan, Value as _};
use crate::made::nodes::{is_node, lemma_box_says, lemma_ref_says, lemma_union_says};
use crate::made::{dressed, each, lemma_dressed_plan, lemma_under, module_says, says_plan};
use crate::words::{BoxRows, Dialect};
use opentide_sigma::rule::{Correlation, Document, File, Word};

verus! {

/// The plans with names of more plans begin with those of fewer.
pub(super) proof fn lemma_named_grows(
    all: Seq<Document>,
    had: Seq<(Text, formal::Json)>,
    has: Seq<(Text, formal::Json)>,
)
    requires
        had.is_prefix_of(has),
    ensures
        named_of(all, had).is_prefix_of(named_of(all, has)),
{
    assert(named_of(all, had) =~= named_of(all, has).take(had.len() as int));
}

/// What a word stands for, it stands for when more plans are named.
pub(super) proof fn lemma_stands_wider(
    all: Seq<Document>,
    had: Named,
    has: Named,
    path: Seq<int>,
    word: Text,
    q: means::Plan,
)
    requires
        had.is_prefix_of(has),
        stands_for(all, had, path, word, q),
    ensures
        stands_for(all, has, path, word, q),
{
    if let Some(n) = find_from(all, word, 0) {
        if exists|k: int|
            0 <= k < had.len() && (#[trigger] had[k]).1 == n && q == (means::Plan::Ref {
                plan: had[k].0,
            }) {
            let k = choose|k: int|
                0 <= k < had.len() && (#[trigger] had[k]).1 == n && q == (means::Plan::Ref {
                    plan: had[k].0,
                });
            assert(has[k] == had[k]);
        }
    }
}

/// What a rule finds, it finds when more plans are named.
pub(super) proof fn lemma_lowered_wider(
    all: Seq<Document>,
    dialect: Dialect,
    had: Named,
    has: Named,
    path: Seq<int>,
    n: int,
    inner: bool,
    p: means::Plan,
)
    requires
        had.is_prefix_of(has),
        is_lowered(all, dialect, had, path, n, inner, p),
    ensures
        is_lowered(all, dialect, has, path, n, inner, p),
{
    if all[n].action is None {
        if let opentide_sigma::rule::What::Correlation(of) = all[n].what {
            let qs = choose|qs: Seq<means::Plan>| #[trigger]
                stand_for(all, had, path, of, qs) && if super::super::correlated::has_meaning(
                    super::super::book::rules_of(all),
                    of,
                ) {
                    super::super::correlation::says::correlates(
                        super::super::book::rules_of(all),
                        of,
                        inner,
                        qs,
                        p,
                    )
                } else {
                    super::super::book::asks_over(p, qs)
                };
            assert forall|k: int| 0 <= k < qs.len() implies stands_for(
                all,
                has,
                path,
                of.rules@[k].text@,
                #[trigger] qs[k],
            ) by {
                lemma_stands_wider(all, had, has, path, of.rules@[k].text@, qs[k]);
            }
            assert(stand_for(all, has, path, of, qs));
            assert(is_of(all, has, path, of, inner, p));
        }
    }
}

/// What a part of `main` is, it is when more plans are named.
pub(super) proof fn lemma_part_wider(
    all: Seq<Document>,
    dialect: Dialect,
    had: Named,
    has: Named,
    mains: Seq<int>,
    raised: Seq<int>,
    i: int,
    p: means::Plan,
)
    requires
        had.is_prefix_of(has),
        is_part(all, dialect, had, mains, raised, i, p),
    ensures
        is_part(all, dialect, has, mains, raised, i, p),
{
    if i < mains.len() {
        lemma_lowered_wider(all, dialect, had, has, seq![mains[i]], mains[i], false, p);
    } else if i < mains.len() + raised.len() {
        let k = choose|k: int|
            0 <= k < had.len() && (#[trigger] had[k]).1 == raised[i - mains.len()] && p == (
            means::Plan::Ref { plan: had[k].0 });
        assert(has[k] == had[k]);
    }
}

/// The rule that a name is of is one of them, and is no filter.
pub(super) proof fn lemma_found(all: Seq<Document>, name: Text, from: nat)
    ensures
        find_from(all, name, from) matches Some(n) ==> from <= n < all.len() && is_called(
            all[n],
            name,
        ),
    decreases all.len() - from,
{
    if from < all.len() && !is_called(all[from as int], name) {
        lemma_found(all, name, from + 1);
    }
}

/// The plan of one more rule, made of those there are, keeps each what its rule finds.
pub(super) proof fn lemma_one_more_plan(
    all: Seq<Document>,
    dialect: Dialect,
    plans: Seq<(Text, formal::Json)>,
    name: Text,
    plan: formal::Json,
    word: Text,
    n: int,
    path: Seq<int>,
)
    requires
        all_lowered(all, dialect, plans),
        name == "rule::"@ + word,
        find_from(all, word, 0) == Some(n),
        forall|k: int| 0 <= k < plans.len() ==> (#[trigger] named_of(all, plans)[k]).1 != n,
        forall|p: means::Plan| #[trigger]
            says_plan(plan, p) ==> is_lowered(all, dialect, named_of(all, plans), path, n, true, p),
    ensures
        all_lowered(all, dialect, plans.push((name, plan))),
        named_of(all, plans.push((name, plan))) == named_of(all, plans).push((name, n)),
{
    reveal_strlit("rule::");
    lemma_found(all, word, 0);
    assert(name.skip("rule::"@.len() as int) =~= word);
    assert(name.take("rule::"@.len() as int) =~= "rule::"@);
    let has = plans.push((name, plan));
    let (before, named) = (named_of(all, plans), named_of(all, has));
    assert(named =~= before.push((name, n)));
    assert forall|i: int, j: int| 0 <= i < j < named.len() implies (#[trigger] named[i]).0 != (
    #[trigger] named[j]).0 && named[i].1 != named[j].1 by {
        assert(named[i] == before[i]);
        if j == plans.len() {
            assert(before[i].1 != n);
            // The same name would be of the same rule.
            assert(before[i].0 == name ==> before[i].1 == n);
        } else {
            assert(named[j] == before[j]);
        }
    }
    assert forall|k: int| 0 <= k < named.len() implies {
        &&& (#[trigger] has[k]).0.len() >= "rule::"@.len()
        &&& has[k].0.take("rule::"@.len() as int) == "rule::"@
        &&& 0 <= named[k].1 < all.len()
        &&& forall|p: means::Plan| #[trigger]
            says_plan(has[k].1, p) ==> exists|path: Seq<int>| #[trigger]
                is_lowered(all, dialect, named.take(k), path, named[k].1, true, p)
    } by {
        if k < plans.len() {
            assert(has[k] == plans[k]);
            assert(named[k] == before[k]);
            assert(named.take(k) =~= before.take(k));
        } else {
            assert(named.take(k) =~= before);
            assert forall|p: means::Plan| #[trigger] says_plan(has[k].1, p) implies exists|
                way: Seq<int>,
            | #[trigger]
                is_lowered(all, dialect, named.take(k), way, named[k].1, true, p) by {
                assert(is_lowered(all, dialect, named.take(k), path, named[k].1, true, p));
            }
        }
    }
}

/// A `ref` to a plan is read as one.
pub(super) proof fn lemma_ref_read(j: formal::Json, name: Text, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(j, "ref"@, seq![("plan"@, formal::Json::Str(name))]),
    ensures
        p == (means::Plan::Ref { plan: name }),
{
    reveal_strlit("node");
    reveal_strlit("plan");
    let all = seq![("node"@, formal::Json::Str("ref"@))] + seq![("plan"@, formal::Json::Str(name))];
    lemma_under(all, "node"@, 0);
    lemma_under(all, "plan"@, 1);
    lemma_ref_says(j, p);
}

/// A `union` of some plans, also of one, is read as their rows together.
pub(super) proof fn lemma_union_read(j: formal::Json, parts: Seq<Plan>, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(j, "union"@, seq![("inputs"@, each(parts))]),
    ensures
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == parts.len()
            && forall|i: int|
            0 <= i < parts.len() ==> says_plan(parts[i].formal(), #[trigger] inputs[i]),
{
    reveal_strlit("node");
    reveal_strlit("inputs");
    reveal_strlit("tag");
    let all = seq![("node"@, formal::Json::Str("union"@))] + seq![("inputs"@, each(parts))];
    lemma_under(all, "node"@, 0);
    lemma_under(all, "inputs"@, 1);
    lemma_under(all, "tag"@, -1);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "inputs"@) == member(all, "inputs"@));
    assert(get(j, "tag"@) == member(all, "tag"@));
    lemma_union_says(j, p);
    let inputs = p->Union_inputs;
    let written = each(parts)->List_0;
    assert forall|i: int| 0 <= i < parts.len() implies says_plan(
        parts[i].formal(),
        #[trigger] inputs[i],
    ) by {
        assert(written[i] == parts[i].formal());
    }
}

/// A box over some plans, with nothing else said of it, is read as its call over them.
proof fn lemma_box_over(of: Boxed, parts: Seq<Plan>, j: formal::Json, p: means::Plan)
    requires
        of.reads is None,
        of.same_answer is None,
        of.on_failure is None,
        says_plan(j, p),
        is_node(
            j,
            "box"@,
            of.says().insert(1, ("inputs"@, each(parts))).push(("rows"@, BoxRows::Any.formal())),
        ),
    ensures
        p matches means::Plan::Opaque { inputs, .. } && inputs.len() == parts.len() && forall|
            i: int,
        |
            0 <= i < parts.len() ==> says_plan(parts[i].formal(), #[trigger] inputs[i]),
{
    reveal_strlit("node");
    reveal_strlit("box");
    reveal_strlit("inputs");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("rows");
    let list = of.says().insert(1, ("inputs"@, each(parts))).push(("rows"@, BoxRows::Any.formal()));
    assert(list + Seq::empty() =~= list);
    lemma_box_says(of, each(parts), BoxRows::Any.formal(), None, j, p);
    let all = seq![("node"@, formal::Json::Str("box"@))] + list;
    assert(of.says().len() == 3);
    lemma_under(all, "inputs"@, 2);
    assert(get(j, "inputs"@) == member(all, "inputs"@));
    let inputs = p->Opaque_inputs;
    let written = each(parts)->List_0;
    assert forall|i: int| 0 <= i < parts.len() implies says_plan(
        parts[i].formal(),
        #[trigger] inputs[i],
    ) by {
        assert(written[i] == parts[i].formal());
    }
}

/// A box over every event, with nothing else said of it, is read as a question for its rows.
pub(super) proof fn lemma_asked_read(
    inputs: Seq<Plan>,
    call: Boxed,
    asked: formal::Json,
    r: formal::Json,
)
    requires
        inputs.len() == 1,
        forall|p: means::Plan| #[trigger] says_plan(inputs[0].formal(), p) ==> reads_all(p),
        call.reads is None,
        call.same_answer is None,
        call.on_failure is None,
        is_node(
            asked,
            "box"@,
            call.says().insert(1, ("inputs"@, each(inputs))).push(("rows"@, BoxRows::Any.formal())),
        ),
        dressed(r, asked),
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> asks_every_event(p),
{
    assert forall|p: means::Plan| #[trigger] says_plan(r, p) implies asks_every_event(p) by {
        lemma_dressed_plan(r, asked, p);
        lemma_box_over(call, inputs, asked, p);
        assert(says_plan(inputs[0].formal(), p->Opaque_inputs[0]));
    }
}

// ---- the whole file: `file` ----
/// Whether some plans are all the parts of `main`, with the rules that `generate` adds.
pub(super) open spec fn are_main_parts(
    all: Seq<Document>,
    dialect: Dialect,
    named: Named,
    mains: Seq<int>,
    raised: Seq<int>,
    drafts: Seq<Plan>,
) -> bool {
    &&& are_raised(all, mains, raised)
    &&& drafts.len() == mains.len() + raised.len() + without_a_rule(all, mains, all.len())
    &&& all_parts(all, dialect, named, mains, raised, drafts)
}

/// Whether each of some plans is the part of `main` at its place.
pub(super) open spec fn all_parts(
    all: Seq<Document>,
    dialect: Dialect,
    named: Named,
    mains: Seq<int>,
    raised: Seq<int>,
    drafts: Seq<Plan>,
) -> bool {
    forall|i: int, p: means::Plan|
        0 <= i < drafts.len() && #[trigger] says_plan(drafts[i].formal(), p) ==> is_part(
            all,
            dialect,
            named,
            mains,
            raised,
            i,
            p,
        )
}

/// One part more, made when more plans are named: the rows of a main, or what a word stands for.
pub(super) proof fn lemma_one_more_part(
    all: Seq<Document>,
    dialect: Dialect,
    had: Seq<(Text, formal::Json)>,
    has: Seq<(Text, formal::Json)>,
    mains: Seq<int>,
    raised: Seq<int>,
    drafts: Seq<Plan>,
    one: Plan,
)
    requires
        had.is_prefix_of(has),
        all_parts(all, dialect, named_of(all, had), mains, raised, drafts),
        ({
            let (i, named) = (drafts.len() as int, named_of(all, has));
            ||| i < mains.len() && forall|p: means::Plan| #[trigger]
                says_plan(one.formal(), p) ==> is_lowered(
                    all,
                    dialect,
                    named,
                    seq![mains[i]],
                    mains[i],
                    false,
                    p,
                )
            ||| i >= mains.len() && exists|word: Text|
                {
                    &&& find_from(all, word, 0) == if i < mains.len() + raised.len() {
                        Some(raised[i - mains.len()])
                    } else {
                        None
                    }
                    &&& forall|p: means::Plan| #[trigger]
                        says_plan(one.formal(), p) ==> stands_for(all, named, Seq::empty(), word, p)
                }
        }),
    ensures
        all_parts(all, dialect, named_of(all, has), mains, raised, drafts.push(one)),
{
    let now = drafts.push(one);
    let (less, more) = (named_of(all, had), named_of(all, has));
    lemma_named_grows(all, had, has);
    assert forall|i: int, p: means::Plan|
        0 <= i < now.len() && #[trigger] says_plan(now[i].formal(), p) implies is_part(
        all,
        dialect,
        more,
        mains,
        raised,
        i,
        p,
    ) by {
        if i < drafts.len() {
            assert(now[i] == drafts[i]);
            lemma_part_wider(all, dialect, less, more, mains, raised, i, p);
        } else if i >= mains.len() {
            let word = choose|word: Text|
                {
                    &&& find_from(all, word, 0) == if i < mains.len() + raised.len() {
                        Some(raised[i - mains.len()])
                    } else {
                        None
                    }
                    &&& forall|p: means::Plan| #[trigger]
                        says_plan(one.formal(), p) ==> stands_for(all, more, Seq::empty(), word, p)
                };
            assert(stands_for(all, more, Seq::empty(), word, p));
        }
    }
}

/// Where there is no main, nothing is added.
pub(super) proof fn lemma_no_mains(all: Seq<Document>, mains: Seq<int>, raised: Seq<int>, n: nat)
    requires
        mains.len() == 0,
        are_raised(all, mains, raised),
    ensures
        raised.len() == 0,
        without_a_rule(all, mains, n) == 0,
    decreases n,
{
    assert forall|m: int| !#[trigger] generates(all, mains, m) by {}
    if raised.len() > 0 {
        assert(!mains.contains(raised[0]));
    }
    if n > 0 {
        lemma_no_mains(all, mains, raised, (n - 1) as nat);
    }
}

/// The plans with names, and `main` after them, are each under its name in a module that has them.
proof fn lemma_plans_of(
    all: Seq<Document>,
    dialect: Dialect,
    plans: Seq<(Text, formal::Json)>,
    main: formal::Json,
    m: means::Module,
)
    requires
        all_lowered(all, dialect, plans),
        module_says(m, plans.push(("main"@, main))),
    ensures
        are_lowered(all, dialect, named_of(all, plans), m.plans),
        m.plans.contains_key("main"@),
        says_plan(main, m.plans["main"@]),
{
    reveal_strlit("rule::");
    reveal_strlit("main");
    let every = plans.push(("main"@, main));
    let named = named_of(all, plans);
    lemma_under(every, "main"@, plans.len() as int);
    assert(member(every, "main"@) == Some(main));
    assert(m.plans.dom().contains("main"@));
    assert forall|k: int| 0 <= k < named.len() implies {
        &&& m.plans.contains_key((#[trigger] named[k]).0)
        &&& named[k].0 != "main"@
        &&& exists|path: Seq<int>| #[trigger]
            is_lowered(all, dialect, named.take(k), path, named[k].1, true, m.plans[named[k].0])
    } by {
        let name = named[k].0;
        assert(name == plans[k].0);
        // Its name is longer than `main`.
        assert(plans[k].0.len() >= "rule::"@.len());
        assert(name != "main"@);
        assert forall|j: int| k < j < every.len() implies (#[trigger] every[j]).0 != name by {
            if j < plans.len() {
                assert(named[j].0 == plans[j].0);
                assert(named[k].0 != named[j].0);
            }
        }
        lemma_under(every, name, k);
        assert(member(every, name) == Some(plans[k].1));
        assert(m.plans.dom().contains(name));
        assert(says_plan(plans[k].1, m.plans[name]));
    }
}

/// The module of the plans with names and of the parts of `main` is what the file finds.
pub(super) proof fn lemma_book(
    m: means::Module,
    dialect: Dialect,
    own: File,
    others: Seq<File>,
    plans: Seq<(Text, formal::Json)>,
    mains: Seq<int>,
    raised: Seq<int>,
    drafts: Seq<Plan>,
    main: formal::Json,
)
    requires
        all_lowered(all_documents(own, others), dialect, plans),
        are_mains(all_documents(own, others), own.documents@.len(), mains),
        are_raised(all_documents(own, others), mains, raised),
        mains.len() == 0 ==> raised.len() == 0 && without_a_rule(
            all_documents(own, others),
            mains,
            all_documents(own, others).len(),
        ) == 0,
        drafts.len() == mains.len() + raised.len() + without_a_rule(
            all_documents(own, others),
            mains,
            all_documents(own, others).len(),
        ),
        drafts.len() > 0,
        all_parts(
            all_documents(own, others),
            dialect,
            named_of(all_documents(own, others), plans),
            mains,
            raised,
            drafts,
        ),
        forall|p: means::Plan| #[trigger] says_plan(main, p) ==> together(p, drafts),
        module_says(m, plans.push(("main"@, main))),
    ensures
        is_book(m, dialect, own, others),
{
    let all = all_documents(own, others);
    let named = named_of(all, plans);
    lemma_plans_of(all, dialect, plans, main, m);
    let p = m.plans["main"@];
    assert(together(p, drafts));
    let each = |i: int, one: means::Plan| is_part(all, dialect, named, mains, raised, i, one);
    if drafts.len() == 1 {
        assert(says_plan(drafts[0].formal(), p));
        assert(each(0, p));
    } else {
        let inputs = p->Union_inputs;
        assert forall|i: int| 0 <= i < drafts.len() implies #[trigger] each(i, inputs[i]) by {
            assert(says_plan(drafts[i].formal(), inputs[i]));
        }
    }
    assert(joins(p, drafts.len(), each));
    assert(are_lowered(all, dialect, named, m.plans));
    assert(are_mains(all, own.documents@.len(), mains));
    assert(are_raised(all, mains, raised));
}

// ---- the plan of a correlation: `correlation::lower` ----
/// The words of the correlation being lowered are ones that its rule names.
pub(in crate::sigma) proof fn lemma_named_here(
    rules: Rules<'_>,
    plans: Seq<(Text, formal::Json)>,
    of: Correlation,
)
    requires
        rules.knows(plans),
        rules.path().len() > 0,
        correlation_at(rules.documents(), rules.path().last()) == Some(of),
        rules.documents()[rules.path().last()].action is None,
    ensures
        forall|i: int|
            0 <= i < of.rules@.len() ==> may_name(
                rules.documents(),
                rules.path(),
                (#[trigger] of.rules@[i]).text@,
            ),
{
    let all = rules.documents();
    assert forall|i: int| 0 <= i < of.rules@.len() implies may_name(
        all,
        rules.path(),
        (#[trigger] of.rules@[i]).text@,
    ) by {
        if let Some(n) = find_from(all, of.rules@[i].text@, 0) {
            assert(super::super::book::names(all, rules.path().last(), n));
        }
    }
}

/// Whether the first drafts are of plans that stand for the first words.
pub(in crate::sigma) open spec fn stand_for_first(
    all: Seq<Document>,
    named: Named,
    path: Seq<int>,
    words: Seq<Word>,
    drafts: Seq<Plan>,
) -> bool {
    &&& drafts.len() <= words.len()
    &&& forall|i: int, q: means::Plan|
        0 <= i < drafts.len() && #[trigger] says_plan(drafts[i].formal(), q) ==> stands_for(
            all,
            named,
            path,
            words[i].text@,
            q,
        )
}

/// One input more, made when more plans are named.
pub(in crate::sigma) proof fn lemma_one_more_input(
    all: Seq<Document>,
    had: Seq<(Text, formal::Json)>,
    has: Seq<(Text, formal::Json)>,
    path: Seq<int>,
    words: Seq<Word>,
    drafts: Seq<Plan>,
    one: Plan,
)
    requires
        had.is_prefix_of(has),
        stand_for_first(all, named_of(all, had), path, words, drafts),
        drafts.len() < words.len(),
        forall|q: means::Plan| #[trigger]
            says_plan(one.formal(), q) ==> stands_for(
                all,
                named_of(all, has),
                path,
                words[drafts.len() as int].text@,
                q,
            ),
    ensures
        stand_for_first(all, named_of(all, has), path, words, drafts.push(one)),
{
    let now = drafts.push(one);
    let (less, more) = (named_of(all, had), named_of(all, has));
    lemma_named_grows(all, had, has);
    assert forall|i: int, q: means::Plan|
        0 <= i < now.len() && #[trigger] says_plan(now[i].formal(), q) implies stands_for(
        all,
        more,
        path,
        words[i].text@,
        q,
    ) by {
        if i < drafts.len() {
            assert(now[i] == drafts[i]);
            lemma_stands_wider(all, less, more, path, words[i].text@, q);
        }
    }
}

/// The readings of the drafts of all the words are the plans that stand for them.
proof fn lemma_read_stand(
    all: Seq<Document>,
    named: Named,
    path: Seq<int>,
    of: Correlation,
    drafts: Seq<Plan>,
    qs: Seq<means::Plan>,
)
    requires
        stand_for_first(all, named, path, of.rules@, drafts),
        drafts.len() == of.rules@.len(),
        qs.len() == drafts.len(),
        forall|i: int| 0 <= i < qs.len() ==> says_plan(drafts[i].formal(), #[trigger] qs[i]),
    ensures
        stand_for(all, named, path, of, qs),
{
    assert forall|i: int| 0 <= i < qs.len() implies stands_for(
        all,
        named,
        path,
        of.rules@[i].text@,
        #[trigger] qs[i],
    ) by {
        assert(says_plan(drafts[i].formal(), qs[i]));
    }
}

/// Where the correlation has a plan, that is what it is of.
pub(in crate::sigma) proof fn lemma_found_is_of(
    all: Seq<Document>,
    named: Named,
    path: Seq<int>,
    of: Correlation,
    inner: bool,
    drafts: Seq<Plan>,
    made: Plan,
    r: formal::Json,
)
    requires
        stand_for_first(all, named, path, of.rules@, drafts),
        drafts.len() == of.rules@.len(),
        has_meaning(rules_of(all), of),
        finds(rules_of(all), of, inner, drafts, made),
        dressed(r, made.formal()),
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> is_of(all, named, path, of, inner, p),
{
    let said = rules_of(all);
    assert forall|p: means::Plan| #[trigger] says_plan(r, p) implies is_of(
        all,
        named,
        path,
        of,
        inner,
        p,
    ) by {
        lemma_dressed_plan(r, made.formal(), p);
        let qs = choose|qs: Seq<means::Plan>| #[trigger]
            super::super::correlation::says::are_plans(drafts, qs) && correlates(
                said,
                of,
                inner,
                qs,
                p,
            );
        lemma_read_stand(all, named, path, of, drafts, qs);
        assert(stand_for(all, named, path, of, qs));
    }
}

/// A correlation that names no rule is a question about every event.
pub(in crate::sigma) proof fn lemma_none_is_of(
    all: Seq<Document>,
    named: Named,
    path: Seq<int>,
    of: Correlation,
    inner: bool,
    r: formal::Json,
)
    requires
        of.rules@.len() == 0,
        !has_meaning(rules_of(all), of),
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> is_a_question(p),
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> is_of(all, named, path, of, inner, p),
{
    assert forall|p: means::Plan| #[trigger] says_plan(r, p) implies is_of(
        all,
        named,
        path,
        of,
        inner,
        p,
    ) by {
        let qs = Seq::<means::Plan>::empty();
        assert(stand_for(all, named, path, of, qs));
        assert(asks_over(p, qs));
    }
}

/// A correlation without a meaning is a box over the rows of the rules it names.
pub(in crate::sigma) proof fn lemma_boxed_is_of(
    all: Seq<Document>,
    named: Named,
    path: Seq<int>,
    of: Correlation,
    inner: bool,
    drafts: Seq<Plan>,
    others: Seq<Plan>,
    call: Boxed,
    boxed: formal::Json,
    r: formal::Json,
)
    requires
        stand_for_first(all, named, path, of.rules@, drafts),
        drafts.len() == of.rules@.len(),
        others.len() == drafts.len(),
        others.len() > 0,
        forall|i: int|
            0 <= i < others.len() ==> (#[trigger] others[i]).formal() == drafts[i].formal(),
        !has_meaning(rules_of(all), of),
        call.reads is None,
        call.same_answer is None,
        call.on_failure is None,
        is_node(
            boxed,
            "box"@,
            call.says().insert(1, ("inputs"@, each(others))).push(("rows"@, BoxRows::Any.formal())),
        ),
        dressed(r, boxed),
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> is_of(all, named, path, of, inner, p),
{
    assert forall|p: means::Plan| #[trigger] says_plan(r, p) implies is_of(
        all,
        named,
        path,
        of,
        inner,
        p,
    ) by {
        lemma_dressed_plan(r, boxed, p);
        lemma_box_over(call, others, boxed, p);
        let qs = p->Opaque_inputs;
        assert forall|i: int| 0 <= i < qs.len() implies says_plan(
            drafts[i].formal(),
            #[trigger] qs[i],
        ) by {
            assert(says_plan(others[i].formal(), qs[i]));
        }
        lemma_read_stand(all, named, path, of, drafts, qs);
        assert(asks_over(p, qs));
        assert(stand_for(all, named, path, of, qs));
    }
}

} // verus!
