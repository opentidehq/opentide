//! The patterns that a module writes, each read before the run. "A pattern
//! that it does not read has no meaning", and `evaluate` "MUST refuse it by
//! name", also one that no row reaches (specs/mir.md, "Regular expressions").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, taken as formal_taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{extends, holds_open, holds_part};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, open_in, opens};
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_pattern;
use opentide_semantics::words::{Case, Dialect, Span};

use crate::budget::Budget;
#[cfg(verus_keep_ghost)]
use crate::check::named_once;
#[cfg(verus_keep_ghost)]
use crate::gathered::{alert_roots, among, gathered, lemma_holds, plan_roots};
use crate::gathered::{of_parts, of_plans, roots_of_alert};
use crate::given::{Answer, Ended, Given, Lacks, place_of};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by, is_unanswered, lacking, lemma_open_both};
use crate::keyed;
use crate::module::{CaptureGroup, Choice, Function, Module, Op, Predicate, Term, Test};
use crate::option::word;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
use crate::pattern::needed;
use crate::read::DEEPEST;
#[cfg(verus_keep_ghost)]
use crate::rules::{first_names, lemma_named};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, module_of, named_plans_of};
use crate::walk::Found;
use crate::words::Worded;

/// How the pattern of one part is read.
#[verus_verify]
#[derive(Clone, Copy)]
struct Sought<'a> {
    dialect: Dialect,
    flags: &'a str,
    case: Case,
    asks: Asks,
    /// Whether a list stands for each value in it, as among the values of a
    /// test. Else only one text is a pattern, as for a `replace`.
    listed: bool,
}

/// The value of an option, where the environment has one. Without one the run
/// says what it lacks, if it gets there.
#[verus_spec(r =>
    requires
        are_open(*g, open_in(chosen(*c))),
    ensures
        r matches Some(v) ==> forall|e: Env| #[trigger] extends(e, given_by(*g))
            ==> formal_taken(e, chosen(*c)) == v,
)]
fn taken<T: Worded>(g: &Given<'_>, c: &Choice<T>) -> Option<T> {
    word(g, c).ok()
}

/// Reads one pattern.
#[verus_spec(r =>
    ensures
        match r {
            Ok(()) => read_pattern(by.dialect, pattern@, by.flags@, by.case, by.asks) is Some,
            Err(why) => is_unanswered(why),
        },
)]
fn one(pattern: &str, by: Sought<'_>, budget: &Budget) -> Result<(), Ended> {
    needed(by.dialect, pattern, by.flags, by.case, by.asks, budget)?;
    Ok(())
}

/// Reads a value that is a pattern, or a list of them. "A list of one value is
/// that value."
#[verus_spec(r =>
    ensures
        match r {
            Ok(()) => true,
            Err(why) => is_unanswered(why),
        },
)]
fn constant(of: &Value, by: Sought<'_>, budget: &Budget) -> Result<(), Ended> {
    match keyed::one(of) {
        Value::Str(pattern) => one(pattern.as_str(), by, budget),
        Value::List(all) if by.listed => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= all@.len(),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                if let Value::Str(pattern) = keyed::one(&all[i]) {
                    one(pattern.as_str(), by, budget)?;
                }
                i += 1;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// Reads the patterns that a term writes: a constant, each candidate of an open
/// term, the answer to one with no candidates, and each branch of a `choose`.
/// `deep` is how far it may still go, which no module that was read is beyond.
#[verus_spec(r =>
    ensures
        match r {
            Ok(()) => true,
            Err(why) => is_unanswered(why),
        },
    decreases deep,
)]
fn written(
    g: &Given<'_>,
    of: &Term,
    by: Sought<'_>,
    budget: &Budget,
    deep: usize,
) -> Result<(), Ended> {
    if deep == 0 {
        return Err(Ended::Lacks(Lacks::Depth));
    }
    budget.spend(1)?;
    match of {
        Term::Const(v) => constant(v, by, budget),
        Term::Open(open) => {
            let Some(all) = &open.candidates else {
                // An answer that is not there is left to the run.
                if let Some(at) = place_of(&g.env.open, open.id.as_str()) {
                    if let Answer::Is(v) = &g.env.open[at].1 {
                        return constant(v, by, budget);
                    }
                }
                return Ok(());
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= all@.len(), deep > 0,
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                written(g, &all[i], by, budget, deep - 1)?;
                i += 1;
            }
            Ok(())
        }
        Term::Choose(cases, otherwise) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= cases@.len(), deep > 0,
                decreases cases@.len() - i,
            ))]
            while i < cases.len() {
                written(g, &cases[i].1, by, budget, deep - 1)?;
                i += 1;
            }
            match otherwise {
                Some(of) => written(g, of, by, budget, deep - 1),
                None => Ok(()),
            }
        }
        _ => Ok(()),
    }
}

/// Reads the patterns of a test with `regex`.
#[verus_spec(r =>
    requires
        are_open(*g, formal::test_opens(crate::view::test_of(*test))),
    ensures
        match r {
            Ok(()) => true,
            Err(why) => is_unanswered(why),
        },
)]
fn of_test(g: &Given<'_>, test: &Test, budget: &Budget) -> Result<(), Ended> {
    let Op::Regex(dialect, flags, span) = &test.op else {
        return Ok(());
    };
    proof! { broadcast use lemma_open_both; }
    let (Some(dialect), Some(case), Some(span)) =
        (taken(g, dialect), taken(g, &test.case), taken(g, span))
    else {
        return Ok(());
    };
    let by = Sought {
        dialect,
        flags: flags.as_str(),
        case,
        asks: if matches!(span, Span::Whole) {
            Asks::Whole
        } else {
            Asks::Part
        },
        listed: true,
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= test.values@.len(),
        decreases test.values@.len() - i,
    ))]
    while i < test.values.len() {
        written(g, &test.values[i], by, budget, DEEPEST)?;
        i += 1;
    }
    Ok(())
}

/// Reads the pattern of a `capture`, or of a `replace` that has a `dialect`.
#[verus_spec(r =>
    requires
        are_open(*g, formal::function_opens(crate::view::function_of(*f))),
    ensures
        match r {
            Ok(()) => true,
            Err(why) => is_unanswered(why),
        },
)]
fn of_function(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Term>,
    budget: &Budget,
) -> Result<(), Ended> {
    proof! { broadcast use lemma_open_both; }
    match f {
        Function::Capture {
            pattern,
            dialect,
            case,
            flags,
            group,
            all,
            ..
        } => {
            let (Some(dialect), Some(case), Some(all)) =
                (taken(g, dialect), taken(g, case), taken(g, all))
            else {
                return Ok(());
            };
            // Every match is asked for by number, not by name.
            let named = matches!(group, Some(CaptureGroup::Named));
            let by = Sought {
                dialect,
                flags: flags.as_str(),
                case,
                asks: if all && !named {
                    Asks::Groups
                } else {
                    Asks::First
                },
                listed: false,
            };
            one(pattern.as_str(), by, budget)
        }
        Function::Replace {
            dialect: Some((dialect, flags)),
            case,
            first,
        } => {
            let (Some(dialect), Some(case), Some(first)) =
                (taken(g, dialect), taken(g, case), taken(g, first))
            else {
                return Ok(());
            };
            if args.len() < 2 {
                return Ok(());
            }
            let by = Sought {
                dialect,
                flags: flags.as_str(),
                case,
                asks: if first { Asks::First } else { Asks::Groups },
                listed: false,
            };
            written(g, &args[1], by, budget, DEEPEST)
        }
        _ => Ok(()),
    }
}

/// Reads the patterns that each of some parts writes itself.
#[verus_spec(r =>
    requires
        forall|i: int, k: int|
            0 <= i < all@.len() && 0 <= k < all@[i]@.len() ==> are_open(
                *g,
                opens(part_of((#[trigger] all@[i]@[k]).part)),
            ),
    ensures
        match r {
            Ok(()) => true,
            Err(why) => is_unanswered(why),
        },
)]
fn of_each(g: &Given<'_>, all: &Vec<Vec<Found<'_>>>, budget: &Budget) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|i: int, k: int|
                0 <= i < all@.len() && 0 <= k < all@[i]@.len() ==> are_open(
                    *g,
                    opens(part_of((#[trigger] all@[i]@[k]).part)),
                ),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let found = &all[i];
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < all@.len(),
                k <= found@.len(),
                *found == all@[i as int],
                forall|i: int, k: int|
                    0 <= i < all@.len() && 0 <= k < all@[i]@.len() ==> are_open(
                        *g,
                        opens(part_of((#[trigger] all@[i]@[k]).part)),
                    ),
            decreases found@.len() - k,
        ))]
        while k < found.len() {
            proof! { assert(are_open(*g, opens(part_of(all@[i as int]@[k as int].part)))); }
            match found[k].part {
                Part::Predicate(Predicate::Test(test)) => of_test(g, test, budget)?,
                Part::Term(Term::Call(f, args, _)) => of_function(g, f, args, budget)?,
                _ => {}
            }
            k += 1;
        }
        i += 1;
    }
    Ok(())
}

/// Refuses the first pattern of the module that is not read, with the options
/// that the run would read it with. What the environment does not answer is
/// left to the run.
#[verus_spec(r =>
    requires
        g.module == Some(m),
        named_once(*m),
        opentide_semantics::formed::well_formed(module_of(*m)),
    ensures
        match r {
            Ok(()) => true,
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn refuse_unread(m: &Module, g: &Given<'_>, budget: &Budget) -> Result<(), Ended> {
    let by = Sought {
        dialect: Dialect::Pcre,
        flags: "",
        case: Case::Exact,
        asks: Asks::Every,
        listed: false,
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= m.tokenizers@.len(),
        decreases m.tokenizers@.len() - i,
    ))]
    while i < m.tokenizers.len() {
        one(m.tokenizers[i].1.as_str(), by, budget)?;
        i += 1;
    }
    let all = of_plans(&m.plans);
    let roots = roots_of_alert(&m.alert);
    let above = of_parts(&roots);
    proof! {
        lemma_named(named_plans_of(m.plans));
        assert forall|i: int, k: int|
            0 <= i < all@.len() && 0 <= k < all@[i]@.len() implies are_open(
                *g,
                opens(part_of((#[trigger] all@[i]@[k]).part)),
            ) by {
            let of = part_of(all@[i]@[k].part);
            assert(among(all@, of));
            lemma_holds(module_of(*m), m.plans, all@, above@, of);
            lemma_held(*g, *m, of);
        }
        assert forall|i: int, k: int|
            0 <= i < above@.len() && 0 <= k < above@[i]@.len() implies are_open(
                *g,
                opens(part_of((#[trigger] above@[i]@[k]).part)),
            ) by {
            let of = part_of(above@[i]@[k].part);
            assert(among(above@, of));
            lemma_holds(module_of(*m), m.plans, all@, above@, of);
            lemma_held(*g, *m, of);
        }
    }
    of_each(g, &all, budget)?;
    of_each(g, &above, budget)
}

verus! {

/// The open values of a part of the module are the module's.
proof fn lemma_held(g: Given, m: Module, of: formal::Part)
    requires
        g.module matches Some(of) && *of == m,
        holds_part(module_of(m), of),
    ensures
        are_open(g, opens(of)),
{
    reveal(are_open);
    assert forall|i: int| 0 <= i < opens(of).len() implies holds_open(
        module_of(m),
        #[trigger] opens(of)[i],
    ) by {
        assert(opens(of).contains(opens(of)[i]));
    }
}

} // verus!
