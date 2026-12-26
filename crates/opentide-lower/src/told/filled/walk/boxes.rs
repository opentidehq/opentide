//! A box that reads its arguments alone.

use vstd::prelude::*;

use super::*;

verus! {

/// A box that reads its arguments alone: it is asked about their values, and
/// the environment's answer does not depend on where.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_box_term(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    y: means::Term,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, Shape::Asks, bound),
        term_shape(t) == Some(Shape::Asks),
        form::term_form(readers(e), filled_with(t, h.of)) == Some(y),
    ensures
        formed_at(h, t, e, a, b, y),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Asks, bound, h.of);
    lemma_node(t, Shape::Asks, bound, refs);
    letters!["args" "box" "why" "reads" "same_answer" "on_failure" "holds"];
    reveal(form::term_form);
    reveal(form::opaque);
    assert(y is Opaque);
    let ask = y->Opaque_0;
    lemma_signature(t, e, h.of, ask);
    let written = get(t, "args"@);
    let ys = if written is Some {
        all_of(filled_with(written->0, h.of), readers(e).term)->0
    } else {
        Seq::empty()
    };
    if written is Some {
        lemma_part(t, Shape::Asks, bound, "args"@);
        let list = written->0;
        lemma_box_arguments(h, list, bound, h.of, readers(e));
        lemma_terms_filled(h, list, e, a, b, bound, ys);
        lemma_box_arguments(h, list, bound, refs, readers(e));
    }
    assert(ask.args == as_arguments(ys));
    assert(form::term_form(readers(e), fx) is Some) by {
        lemma_same_signature(t, e, e, h.of, refs, ask);
    }
    lemma_asked_values(h.w, ys, b);
    lemma_box_stops_nothing(h.w, ask, ys, b);
    assert forall|d: nat|
        (#[trigger] form::term_form(readers(d), fx)) is Some implies {
            let x = ((form::term_form(readers(d), fx)))->0;
            term(h.row, x, a)
        == term(h.w, y, b) && term(h.w, y, b) is Ok
        } by {
        if let Some(x) = form::term_form(readers(d), fx) {
            assert(x is Opaque);
            let asked = x->Opaque_0;
            lemma_signature(t, d, refs, asked);
            let xs = if written is Some {
                all_of(filled_with(written->0, refs), readers(d).term)->0
            } else {
                Seq::empty()
            };
            if written is Some {
                lemma_part(t, Shape::Asks, bound, "args"@);
                lemma_box_arguments(h, written->0, bound, refs, readers(d));
            }
            assert(asked.args == as_arguments(xs));
            lemma_asked_values(h.row, xs, a);
            assert(asked.name == ask.name);
            lemma_same_answer(h, asked, ask, xs, ys, a, b);
        }
    }
}

/// Terms as the arguments of a box that names none.
pub open spec fn as_arguments(of: Seq<means::Term>) -> Seq<means::Argument> {
    of.map_values(|x: means::Term| means::Argument::Term(None, x))
}

/// What a box of a tidy template says of itself, however it is filled.
pub open spec fn signed(t: formal::Json, of: means::Opaque) -> bool {
    &&& get(t, "box"@) == Some(formal::Json::Str(of.name))
    &&& of.reads is Args
    &&& of.repeats is Always
    &&& of.on_failure == Some(OnFailure::Missing)
    &&& of.holds is None
}

/// The signature of a box that is read from a filled one.
#[verifier::spinoff_prover]
proof fn lemma_signature(t: formal::Json, e: nat, of: Seq<formal::Json>, ask: means::Opaque)
    requires
        node_is(t, Shape::Asks, Seq::empty()) || exists|bound: Seq<Seq<char>>|
            node_is(t, Shape::Asks, bound),
        form::opaque(readers(e), filled_with(t, of)) == Some(ask),
    ensures
        signed(t, ask),
        match get(t, "args"@) {
            Some(list) => form::arguments(readers(e), filled_with(list, of)) == Some(ask.args),
            None => ask.args == Seq::<means::Argument>::empty(),
        },
{
    let bound = if node_is(t, Shape::Asks, Seq::empty()) {
        Seq::empty()
    } else {
        choose|bound: Seq<Seq<char>>| node_is(t, Shape::Asks, bound)
    };
    lemma_node(t, Shape::Asks, bound, of);
    letters!["args" "box" "why" "reads" "same_answer" "on_failure" "holds" "group" "table"
        "outside" "always" "never" "missing" "drop" "fail" "run"];
    reveal(form::opaque);
    assert forall|a: Depends, b: Depends| #[trigger] a.word() == #[trigger] b.word() implies a
        == b by {}
    assert forall|a: Repeats, b: Repeats| #[trigger] a.word() == #[trigger] b.word() implies a
        == b by {}
    assert forall|a: OnFailure, b: OnFailure| #[trigger] a.word() == #[trigger] b.word() implies a
        == b by {}
    assert(Depends::Args.word() == formal::value_of(formal::Json::Str("args"@)));
    assert(Repeats::Always.word() == formal::value_of(formal::Json::Str("always"@)));
    assert(OnFailure::Missing.word() == formal::value_of(formal::Json::Str("missing"@)));
}

/// A box filled with the names is read where the one filled with the arguments
/// is, if its arguments are.
#[verifier::spinoff_prover]
proof fn lemma_same_signature(
    t: formal::Json,
    e: nat,
    d: nat,
    of: Seq<formal::Json>,
    refs: Seq<formal::Json>,
    ask: means::Opaque,
)
    requires
        exists|bound: Seq<Seq<char>>| node_is(t, Shape::Asks, bound),
        form::term_form(readers(e), filled_with(t, of)) == Some(means::Term::Opaque(ask)),
        term_shape(t) == Some(Shape::Asks),
        get(t, "args"@) matches Some(list) ==> form::arguments(
            readers(d),
            filled_with(list, refs),
        ) is Some,
    ensures
        form::term_form(readers(d), filled_with(t, refs)) is Some,
{
    let bound = choose|bound: Seq<Seq<char>>| node_is(t, Shape::Asks, bound);
    lemma_node(t, Shape::Asks, bound, of);
    lemma_node(t, Shape::Asks, bound, refs);
    letters!["args" "box" "why" "reads" "same_answer" "on_failure" "holds"];
    reveal(form::term_form);
    reveal(form::opaque);
}

/// A box's arguments filled are read as its items are, none of them named.
#[verifier::spinoff_prover]
proof fn lemma_box_arguments(
    h: Case,
    l: formal::Json,
    bound: Seq<Seq<char>>,
    of: Seq<formal::Json>,
    r: form::Readers,
)
    requires
        held(h),
        tidy_at(l, Spot::Terms, bound),
        of == h.of || of == references(h.args.len()),
    ensures
        form::arguments(r, filled_with(l, of)) == match all_of(filled_with(l, of), r.term) {
            Some(xs) => Some(as_arguments(xs)),
            None => None,
        },
{
    assert forall|i: int| 0 <= i < of.len() implies plainly(#[trigger] of[i]) by {
        if of == h.of {
            assert(plainly(h.of[i]));
        } else {
            lemma_reference_plainly(i);
        }
    }
    lemma_items(l, bound, of);
    let from = sources(l->List_0, l->List_0.len(), of.len());
    let made = filled_items(l, l->List_0.len(), of);
    assert forall|k: int| 0 <= k < made.len() implies unnamed(#[trigger] made[k]) by {
        match from[k] {
            Source::Arg(m) => {
                assert(plainly(of[m]));
                lemma_plain_unnamed(of[m]);
            },
            Source::Item(i) => {
                lemma_tidy_unnamed(l->List_0[i], bound, of);
            },
        }
    }
    let read = |j: formal::Json| form::argument(r, j);
    assert forall|k: int| 0 <= k < made.len() implies #[trigger] read(made[k]) == match (r.term)(
        made[k],
    ) {
        Some(x) => Some(means::Argument::Term(None, x)),
        None => None,
    } by {
        assert(unnamed(made[k]));
    }
    assert(form::arguments(r, filled_with(l, of)) == all_of(filled_with(l, of), read));
    if all_of(filled_with(l, of), r.term) is Some {
        assert forall|k: int| 0 <= k < made.len() implies read(#[trigger] made[k]) is Some by {
            assert((r.term)(made[k]) is Some);
        }
        assert(all_of(filled_with(l, of), read)->0 =~= as_arguments(
            all_of(filled_with(l, of), r.term)->0,
        ));
    } else {
        let k = choose|k: int| 0 <= k < made.len() && !((r.term)(#[trigger] made[k]) is Some);
        assert(read(made[k]) is None);
    }
}

/// A reference has the shape of a term.
proof fn lemma_reference_plainly(i: int)
    ensures
        plainly(referred(i)),
{
    letters!["row" "element"];
    assert("row"@ != "element"@);
    lemma_one("element"@, formal::Json::Str(reference(i)));
    assert(referred(i) == one("element"@, formal::Json::Str(reference(i))));
}

/// The values of a box's arguments are those of its terms.
proof fn lemma_asked_values(w: World, of: Seq<means::Term>, at: Scope)
    ensures
        arguments(w, as_arguments(of), at) == each(of.len(), nth_term(w, of, at)),
{
    lemma_arguments(w, as_arguments(of), at);
    let left = nth_argument(w, as_arguments(of), at);
    let right = nth_term(w, of, at);
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] left(i) == right(i) by {
        assert(as_arguments(of)[i] == means::Argument::Term(None, of[i]));
    }
    each_same(of.len(), left, right);
}

/// A box that gives `missing` where it fails stops nothing.
proof fn lemma_box_stops_nothing(w: World, ask: means::Opaque, of: Seq<means::Term>, at: Scope)
    requires
        ask.on_failure == Some(OnFailure::Missing),
        ask.args == as_arguments(of),
        each(of.len(), nth_term(w, of, at)) is Ok,
    ensures
        term(w, means::Term::Opaque(ask), at) is Ok,
{
    lemma_asked_values(w, of, at);
    reveal(term);
    reveal(reply);
}

/// Two boxes of one signature asked about the same values are answered alike.
#[verifier::spinoff_prover]
proof fn lemma_same_answer(
    h: Case,
    left: means::Opaque,
    right: means::Opaque,
    xs: Seq<means::Term>,
    ys: Seq<means::Term>,
    a: Scope,
    b: Scope,
)
    requires
        held(h),
        left.name == right.name,
        left.reads is Args,
        right.reads is Args,
        left.repeats is Always,
        right.repeats is Always,
        left.on_failure == Some(OnFailure::Missing),
        right.on_failure == Some(OnFailure::Missing),
        left.holds is None,
        right.holds is None,
        left.args == as_arguments(xs),
        right.args == as_arguments(ys),
        each(xs.len(), nth_term(h.row, xs, a)) == each(ys.len(), nth_term(h.w, ys, b)),
    ensures
        term(h.row, means::Term::Opaque(left), a) == term(h.w, means::Term::Opaque(right), b),
{
    lemma_asked_values(h.row, xs, a);
    lemma_asked_values(h.w, ys, b);
    reveal(term);
    reveal(reply);
    if let Ok(values) = each(ys.len(), nth_term(h.w, ys, b)) {
        let one = Ask { call: left, args: values, inputs: Seq::empty(), site: a.site };
        let other = Ask { call: right, args: values, inputs: Seq::empty(), site: b.site };
        assert(must_agree(one, other));
        assert((h.w.env.boxes)(one) == (h.w.env.boxes)(other));
    }
}

} // verus!
