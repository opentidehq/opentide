//! Whether a part of a module is well formed by itself:
//! `opentide_semantics::formed::part_well`, and what is wrong where it is not.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use opentide_semantics::words::{BoxRows, Negative};

use crate::module::*;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
use crate::ratio::fraction;
use crate::rules::*;
#[cfg(verus_keep_ghost)]
use crate::view::*;

/// What is wrong, where something is.
pub(crate) type Verdict = Result<(), &'static str>;

/// What is wrong, unless all of these hold.
macro_rules! rules {
    ($($holds:expr, $says:literal;)*) => {{
        $(
            if !$holds {
                return Err($says);
            }
        )*
    }};
}

/// Whether some step is not a forbidden one.
#[verus_spec(r =>
    ensures
        r == formed::some_wanted(steps_of(*of)),
)]
fn some_wanted(of: &Vec<Step>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] steps_of(*of)[k]).forbid,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !of[i].forbid {
            proof! {
                reveal(formed::some_wanted);
                assert(!steps_of(*of)[i as int].forbid);
            }
            return true;
        }
        i += 1;
    }
    proof! { reveal(formed::some_wanted); }
    false
}

/// Whether some step has a key.
#[verus_spec(r =>
    ensures
        r == formed::some_keyed(steps_of(*of)),
)]
fn some_keyed(of: &Vec<Step>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] steps_of(*of)[k]).by.len() == 0,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !of[i].by.is_empty() {
            proof! {
                reveal(formed::some_keyed);
                assert(step_of(of@[i as int]).by.len() > 0 && steps_of(*of)[i as int].by.len() > 0);
            }
            return true;
        }
        i += 1;
    }
    proof! { reveal(formed::some_keyed); }
    false
}

/// Whether the last step is a forbidden one.
#[verus_spec(r =>
    ensures
        r == (steps_of(*of).len() > 0 && steps_of(*of).last().forbid),
)]
fn ends_forbidden(of: &Vec<Step>) -> bool {
    !of.is_empty() && of[of.len() - 1].forbid
}

/// Whether the key of `until` has as many terms as a step's.
#[verus_spec(r =>
    ensures
        r == formed::until_agrees(steps_of(*steps), match *until {
            Some(of) => Some(until_of(of)),
            None => None,
        }),
)]
fn until_agrees(steps: &Vec<Step>, until: &Option<Until>) -> bool {
    match until {
        Some(of) => !steps.is_empty() && of.by.len() == steps[0].by.len(),
        None => true,
    }
}

/// Whether no answer waits until `within` has passed.
#[verus_spec(r =>
    ensures
        r == (match *of {
            Some(of) => formed::always_is(chosen(of), false),
            None => true,
        }),
)]
fn never_settled(of: &Option<Choice<bool>>) -> bool {
    match of {
        Some(of) => always_is(false, of),
        None => true,
    }
}

/// Whether the keys of all steps have as many terms.
#[verus_spec(r =>
    ensures
        r == formed::keys_agree(steps_of(*of)),
)]
fn keys_agree(of: &Vec<Step>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] steps_of(*of)[k]).by.len() == steps_of(*of)[0].by.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].by.len() != of[0].by.len() {
            proof! {
                reveal(formed::keys_agree);
                assert(step_of(of@[i as int]).by.len() != step_of(of@[0]).by.len() && steps_of(*of)[i as int].by.len() != steps_of(*of)[0].by.len());
            }
            return false;
        }
        i += 1;
    }
    proof! { reveal(formed::keys_agree); }
    true
}

/// Whether a module has a plan of a name.
#[verus_spec(r =>
    ensures
        r == named(named_plans_of(*of)).contains_key(name@),
)]
pub(crate) fn has_plan(of: &Vec<(String, Plan)>, name: &str) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k]).0@ != name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].0.as_str() == name {
            proof! { lemma_has(named_plans_of(*of), name@, i as int); }
            return true;
        }
        i += 1;
    }
    proof! { lemma_has_not(named_plans_of(*of), name@); }
    false
}

/// What is wrong with a node that reads a source, or writes its rows.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    ensures
        (of is Source || of is Values || of is Map || of is Expand || of is Hop || of is Union) ==> (r is Ok <==> formed::plan_well(m, plan_of(*of))),
)]
fn table(of: &Plan) -> Verdict {
    match of {
        Plan::Source { names, .. } => {
            proof! { assert(names_of(*names).len() == names.len()); }
            rules! {
                !names.is_empty(), "a source has no name";
            }
        }
        Plan::Values { columns, rows, .. } => {
            proof! { assert(names_of(*columns).len() == columns.len()); }
            rules! {
                names_once(columns), "a column is there twice";
                rows_well(rows, columns.len()), "a row has not one term for each column";
            }
        }
        Plan::Map {
            set, keep, drop, ..
        } => {
            proof! {
                assert(names_of(drop.names).len() == drop.names.len());
                assert(names_of(drop.like).len() == drop.like.len());
            }
            rules! {
                columns_once(set), "a name is set twice";
                (keep.is_none() || (drop.names.is_empty() && drop.like.is_empty())), "what stays and what goes are not for one `map`";
            }
        }
        Plan::Expand { columns, .. } => {
            proof! { assert(renames_of(*columns).len() == columns.len()); }
            rules! {
                !columns.is_empty(), "an `expand` has no column";
            }
        }
        Plan::Hop { size, step, .. } => {
            rules! {
                positive(size), "a window's `size` is above 0";
                positive(step), "a window's `step` is above 0";
            }
        }
        Plan::Union { inputs, .. } => {
            proof! { assert(plans_of(*inputs).len() == inputs.len()); }
            rules! {
                !inputs.is_empty(), "a `union` has no input";
            }
        }
        _ => {}
    }
    Ok(())
}

/// What is wrong with a group.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    ensures
        (of is Group) ==> (r is Ok <==> formed::plan_well(m, plan_of(*of))),
)]
fn group(of: &Plan) -> Verdict {
    match of {
        Plan::Group {
            names,
            keys,
            aggs,
            max_groups,
            past,
            on_empty,
            ..
        } => {
            proof! { assert(names_of(*names).len() == names.len() && keyed_of(*keys).terms == terms_of(keys.terms) && terms_of(keys.terms).len() == keys.terms.len()); }
            rules! {
                (names.len() == keys.terms.len()), "a key has no name";
                names_once(names), "a name is set twice";
                keyed_well(keys), "a key without `missing_key`";
                is_listed(&keys.list), "the candidates of an open `list_key` are listed";
                (!names.is_empty() || on_empty.is_some()), "a `group` without keys has no `on_empty`";
                (max_groups.is_none() || past.is_some()), "a limit without `past`";
                aggregates_well(aggs, false), "an aggregate lacks something, is for a `window`, or has the name of another";
            }
        }
        _ => {}
    }
    Ok(())
}

/// What is wrong with a node that parts its rows and reads them in order.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    ensures
        (of is Window || of is Session || of is Scan || of is Keep) ==> (r is Ok <==> formed::plan_well(m, plan_of(*of))),
)]
fn rows_in_order(of: &Plan) -> Verdict {
    match of {
        Plan::Window {
            partition, aggs, ..
        } => {
            proof! { assert(aggregates_of(*aggs).len() == aggs.len() && keyed_of(*partition).terms == terms_of(partition.terms) && terms_of(partition.terms).len() == partition.terms.len()); }
            rules! {
                keyed_well(partition), "a key without `missing_key`";
                is_listed(&partition.list), "the candidates of an open `list_key` are listed";
                never_each(partition), "`each` is for a `group`, a `join` or a `sequence`, and `every` for a `group`";
                !aggs.is_empty(), "a `window` has no aggregate";
                aggregates_well(aggs, true), "an aggregate lacks something, counts places and has a `where`, or has the name of another";
            }
        }
        Plan::Session {
            partition,
            max_gap,
            max_span,
            edge,
            ..
        } => {
            proof! { assert(keyed_of(*partition).terms == terms_of(partition.terms) && terms_of(partition.terms).len() == partition.terms.len()); }
            rules! {
                keyed_well(partition), "a key without `missing_key`";
                is_listed(&partition.list), "the candidates of an open `list_key` are listed";
                never_each(partition), "`each` is for a `group`, a `join` or a `sequence`, and `every` for a `group`";
                ((max_gap.is_none() && max_span.is_none()) || edge.is_some()), "a longest time without `edge`";
            }
        }
        Plan::Scan {
            partition,
            state,
            steps,
            ..
        } => {
            proof! { assert(keyed_of(*partition).terms == terms_of(partition.terms) && terms_of(partition.terms).len() == partition.terms.len()); }
            rules! {
                keyed_well(partition), "a key without `missing_key`";
                is_listed(&partition.list), "the candidates of an open `list_key` are listed";
                never_each(partition), "`each` is for a `group`, a `join` or a `sequence`, and `every` for a `group`";
                columns_once(state), "a name is set twice";
                updates_well(steps), "a name is set twice";
            }
        }
        Plan::Keep { per, .. } => {
            proof! { assert(keyed_of(*per).terms == terms_of(per.terms) && terms_of(per.terms).len() == per.terms.len()); }
            rules! {
                keyed_well(per), "a key without `missing_key`";
                is_listed(&per.list), "the candidates of an open `list_key` are listed";
                never_each(per), "`each` is for a `group`, a `join` or a `sequence`, and `every` for a `group`";
            }
        }
        _ => {}
    }
    Ok(())
}

/// What is wrong with a sequence.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    ensures
        (of is Sequence) ==> (r is Ok <==> formed::plan_well(m, plan_of(*of))),
)]
fn sequence(of: &Plan) -> Verdict {
    match of {
        Plan::Sequence {
            steps,
            order,
            in_order,
            reuse,
            within,
            edge,
            settled,
            pick,
            missing,
            list,
            until,
            ..
        } => {
            rules! {
                some_wanted(steps), "a `sequence` has only forbidden steps";
                steps_once(steps), "two steps have one name";
                is_ordered(order), "a `sequence` has no order";
                (within.is_none() || edge.is_some()), "a longest time without `edge`";
                (!some_keyed(steps) || missing.is_some()), "a key without `missing_key`";
                never_every(list), "a `list_key` of `every` is for a `group`";
                is_listed(list), "the candidates of an open `list_key` are listed";
                keys_agree(steps), "the keys of two steps differ in length";
                until_agrees(steps, until), "the keys of `until` and of the steps differ in length";
                (settled.is_some() || !ends_forbidden(steps)), "a forbidden last step needs `settled`";
                (within.is_some() || never_settled(settled)), "`settled: true` needs `within`";
                (never_pending(pick) || (always_is(true, in_order) && always_is(false, reuse))), "`pending` needs `in_order` and no `reuse`";
            }
        }
        _ => {}
    }
    Ok(())
}

/// What is wrong with one of the others.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    ensures
        (of is Fill || of is Join || of is Apply || of is Opaque) ==> (r is Ok <==> formed::plan_well(m, plan_of(*of))),
)]
fn other(of: &Plan) -> Verdict {
    match of {
        Plan::Fill {
            keys,
            step,
            set,
            on_empty,
            ..
        } => {
            proof! { assert(names_of(*keys).len() == keys.len()); }
            rules! {
                (!keys.is_empty() || on_empty.is_some()), "a `fill` without keys has no `on_empty`";
                columns_once(set), "a name is set twice";
                always_leads_on(step), "a `fill`'s `step` is above 0";
            }
        }
        Plan::Join {
            on,
            missing,
            list,
            names,
            ..
        } => {
            proof! { assert(ends_of(*on).len() == on.len()); }
            rules! {
                renames_apart(names), "two columns of a `join` get one name";
                (on.is_empty() || missing.is_some()), "a key without `missing_key`";
                never_every(list), "a `list_key` of `every` is for a `group`";
                is_listed(list), "the candidates of an open `list_key` are listed";
            }
        }
        Plan::Apply {
            params, max, past, ..
        } => {
            rules! {
                columns_once(params), "a name is set twice";
                (max.is_none() || past.is_some()), "a limit without `past`";
            }
        }
        Plan::Opaque { inputs, rows, .. } => {
            proof! { assert(plans_of(*inputs).len() == inputs.len()); }
            rules! {
                (matches!(rows, BoxRows::Any) || inputs.len() == 1), "a box that says what it does to its input's rows has one input";
            }
        }
        _ => {}
    }
    Ok(())
}

/// What is wrong with a plan node.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r is Ok <==> formed::plan_well(module_of(*m), plan_of(*of)),
)]
fn plan(m: &Module, of: &Plan) -> Verdict {
    proof_decl! { let ghost formal = module_of(*m); }
    match of {
        Plan::Ref { plan } => {
            proof! { assert(formal.plans == named(named_plans_of(m.plans))); }
            if has_plan(&m.plans, plan) {
                Ok(())
            } else {
                Err("no plan has this name")
            }
        }
        Plan::Source { .. }
        | Plan::Values { .. }
        | Plan::Map { .. }
        | Plan::Expand { .. }
        | Plan::Hop { .. }
        | Plan::Union { .. } => {
            proof_with! { Ghost(formal) }
            table(of)
        }
        Plan::Group { .. } => {
            proof_with! { Ghost(formal) }
            group(of)
        }
        Plan::Window { .. } | Plan::Session { .. } | Plan::Scan { .. } | Plan::Keep { .. } => {
            proof_with! { Ghost(formal) }
            rows_in_order(of)
        }
        Plan::Sequence { .. } => {
            proof_with! { Ghost(formal) }
            sequence(of)
        }
        Plan::Fill { .. } | Plan::Join { .. } | Plan::Apply { .. } | Plan::Opaque { .. } => {
            proof_with! { Ghost(formal) }
            other(of)
        }
        Plan::Reference { .. }
        | Plan::Alerts { .. }
        | Plan::Filter { .. }
        | Plan::Path { .. }
        | Plan::Write { .. } => Ok(()),
    }
}

/// The least and the most arguments a function takes; `None` for no most.
#[verus_spec(r =>
    ensures
        r.0 == formed::arity(function_of(*of)).0,
        match r.1 {
            Some(most) => formed::arity(function_of(*of)).1 == Some(most as nat),
            None => formed::arity(function_of(*of)).1 is None,
        },
)]
pub(crate) fn arity(of: &Function) -> (usize, Option<usize>) {
    match of {
        Function::Concat { .. } | Function::List => (0, None),
        Function::Least | Function::Greatest | Function::Coalesce { .. } | Function::ListConcat => {
            (1, None)
        }
        Function::ListZip => (2, None),
        Function::Substring { .. } | Function::Slice => (2, Some(3)),
        Function::Replace { .. } => (3, Some(3)),
        Function::Split
        | Function::Join
        | Function::Add
        | Function::Subtract
        | Function::Multiply
        | Function::Divide { .. }
        | Function::Modulo { .. }
        | Function::Pow
        | Function::DateDiff { .. }
        | Function::Get
        | Function::BitAnd
        | Function::BitOr
        | Function::BitXor
        | Function::Atan2
        | Function::IndexOf => (2, Some(2)),
        _ => (1, Some(1)),
    }
}

/// Whether a `cast` counts by something.
#[verus_spec(r =>
    ensures
        r == (function_of(*of) matches means::Function::Cast { unit: Some(unit), .. } ==> unit > 0),
)]
fn counts(of: &Function) -> bool {
    match of {
        Function::Cast {
            unit: Some(unit), ..
        } => *unit > 0,
        _ => true,
    }
}

/// What is wrong with how a number is written.
#[verus_spec(r =>
    ensures
        r is Ok <==> (function_of(*of) matches means::Function::FormatNumber { base, width, separator, negative, .. }
            ==> formed::number_well(base, width, separator, negative)),
)]
fn written(of: &Function) -> Verdict {
    if let Function::FormatNumber {
        base,
        width,
        separator,
        negative,
        ..
    } = of
    {
        rules! {
            matches!(*base, 2 | 8 | 10 | 16), "a `base` is 2, 8, 10 or 16";
            (width.is_none() || separator.is_none()), "`width` and `separator` are not for one number";
            (matches!(negative, Negative::Sign) || *base != 10), "a complement is not in base 10";
        }
    }
    Ok(())
}

/// Whether a logarithm has a base it can be taken to.
#[verus_spec(r =>
    ensures
        r == (function_of(*of) matches means::Function::Log { base: Some(base) }
            ==> formed::is_log_base(base)),
)]
fn has_log_base(of: &Function) -> bool {
    match of {
        Function::Log { base: Some(base) } => {
            proof! { reveal(formed::is_log_base); }
            let by = fraction(base);
            !by.top.is_below()
                && !by.top.is_zero()
                && !matches!(by.top.size.cmp(&by.under), Ordering::Equal)
        }
        _ => true,
    }
}

/// What is wrong with a call.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        of is Call ==> (r is Ok <==> formed::term_well(term_of(*of))),
)]
fn call(of: &Term) -> Verdict {
    if let Term::Call(f, args, _) = of {
        let (least, most) = arity(f);
        proof! { assert(terms_of(*args).len() == args.len() && function_of(*f) == function_of(*f)); }
        let few = match most {
            Some(most) => args.len() <= most,
            None => true,
        };
        rules! {
            (least <= args.len() && few), "a function has too few arguments, or too many";
            counts(f), "a `unit` is above 0";
            has_log_base(f), "the base of a logarithm is above 0 and not 1";
        }
        written(f)?;
    }
    Ok(())
}

/// What is wrong with a term.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r is Ok <==> formed::term_well(term_of(*of)),
)]
fn term(of: &Term) -> Verdict {
    match of {
        Term::Const(v) => rules! {
            in_range(v), "a constant is not in the range of its type, or its names are not in order";
        },
        Term::Call(..) => return call(of),
        Term::Scalar(_, _, params) => rules! {
            columns_once(params), "a name is set twice";
        },
        _ => {}
    }
    Ok(())
}

/// Whether a test's tokenizer is known.
#[verus_spec(r =>
    ensures
        r == (op_of(*of) matches means::Op::Word(tokenizer, _) ==> formed::always_known(named(renames_of(*own)), tokenizer)),
)]
fn known(own: &Vec<(String, String)>, of: &Op) -> bool {
    match of {
        Op::Word(tokenizer, _) => always_known(own, tokenizer),
        _ => true,
    }
}

/// What is wrong with a predicate.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r is Ok <==> formed::predicate_well(module_of(*m), predicate_of(*of)),
)]
fn predicate(m: &Module, of: &Predicate) -> Verdict {
    if let Predicate::Test(of) = of {
        proof! {
            assert(module_of(*m).tokenizers == named(renames_of(m.tokenizers)));
            assert(test_of(*of).op == op_of(of.op));
        }
        rules! {
            known(&m.tokenizers, &of.op), "no tokenizer has this name";
        }
    }
    Ok(())
}

/// What is wrong with a step.
#[verus_spec(r =>
    ensures
        r is Ok <==> formed::step_well(step_of(*of)),
)]
fn step(of: &Step) -> Verdict {
    rules! {
        (of.within.is_none() || of.edge.is_some()), "a longest time without `edge`";
        (of.ties.is_none() || of.forbid), "`ties` is for a forbidden step";
        at_least_one(&of.times), "a step's `times` is at least 1";
    }
    Ok(())
}

/// What is wrong with a part by itself.
#[verus_spec(r =>
    ensures
        r is Ok <==> formed::part_well(module_of(*m), part_of(of)),
)]
pub(crate) fn part(m: &Module, of: Part<'_>) -> Verdict {
    match of {
        Part::Plan(of) => plan(m, of),
        Part::Step(of) => step(of),
        Part::Predicate(of) => predicate(m, of),
        Part::Term(of) => term(of),
    }
}
