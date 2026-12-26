//! What stands between the parts of a term or a predicate and its value: the
//! options of a test taken, and truth values together (specs/mir.md,
//! "Predicates").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{always_known, extends, known_tokenizer};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{op_opens, test_opens};
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means, listed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFailure;

use crate::compared::{Comparison, Operator};
use crate::given::{Ended, Given, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{
    are_open, given_by, lacking, lemma_asks_open, lemma_open_both, lemma_open_none, lemma_some_env,
};
use crate::module::{Choice, Op, Test};
#[cfg(verus_keep_ghost)]
use crate::option::{as_name, is_answered, is_as};
use crate::option::{name, word};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_has_not;
use crate::tested::Testing;
#[cfg(verus_keep_ghost)]
use crate::tested::is_test;
#[cfg(verus_keep_ghost)]
use crate::view::{first_at, lemma_first_at, named, op_of, option_of, renames_of, test_of};
use crate::worded::{Cut, Tokenizer};
#[cfg(verus_keep_ghost)]
use crate::worded::{is_cut, is_tokenizer};

/// How the tokenizer of a name cuts a text; `None` when nothing defines it.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => is_cut(r, named(renames_of(*own)), name@),
            None => !known_tokenizer(named(renames_of(*own)), name@),
        },
)]
fn tokenizer<'a>(own: &'a Vec<(String, String)>, name: &str) -> Option<Cut<'a>> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= own@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] own@[k]).0@ != name@,
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        if own[i].0.as_str() == name {
            proof! {
                let of = renames_of(*own);
                assert(of[i as int] == (own@[i as int].0@, own@[i as int].1@));
                assert forall|k: int| 0 <= k < i implies (#[trigger] of[k]).0 != name@ by {
                    assert(of[k].0 == own@[k].0@);
                }
                lemma_first_at(of, name@);
                assert(first_at(of, name@) == i);
                assert(Seq::new(of.len(), |i: int| of[i].0)[i as int] == name@);
            }
            return Some(Cut::Own(own[i].1.as_str()));
        }
        i += 1;
    }
    proof! {
        lemma_has_not(renames_of(*own), name@);
        reveal(known_tokenizer);
    }
    let by = if name == "letters_digits" {
        Tokenizer::LettersDigits
    } else if name == "ascii" {
        Tokenizer::Ascii
    } else if name == "letters_digits_underscore" {
        Tokenizer::LettersDigitsUnderscore
    } else if name == "not_space" {
        Tokenizer::NotSpace
    } else if name == "uax29" {
        Tokenizer::Uax29
    } else {
        return None;
    };
    Some(Cut::By(by))
}

verus! {

/// Whether a test for a word cuts by a tokenizer that is known.
pub open(crate) spec fn cuts_well(own: Map<Text, Text>, op: means::Op) -> bool {
    op matches means::Op::Word(tokenizer, _) ==> always_known(own, tokenizer)
}

/// A name of no tokenizer is the answer for an open one, of which no candidate
/// is known.
proof fn lemma_unknown(g: Given, own: Map<Text, Text>, of: Choice<String>, taken: String)
    requires
        always_known(own, option_of(of)),
        is_as(g, option_of(of), Ok::<String, Ended>(taken), |v: String| as_name(v)),
        is_answered(g, of),
        !known_tokenizer(own, taken@),
    ensures
        of matches Choice::Open(open) && open.candidates is None && given_by(g).opened.contains_key(
            open.id@,
        ),
{
    reveal(always_known);
    let e = lemma_some_env(*g.env);
    assert(opentide_semantics::env::taken(e, option_of(of)) == taken@);
}

} // verus!
/// How a test compares.
#[verus_spec(r =>
    requires
        cuts_well(named(renames_of(*own)), op_of(*op)),
        are_open(*g, op_opens(op_of(*op))),
    ensures
        match r {
            Ok(r) => forall|e: Env| #[trigger] extends(e, given_by(*g)) ==> crate::compared::is_op(
                r,
                e,
                named(renames_of(*own)),
                op_of(*op),
            ),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
fn operator<'a>(
    g: &Given<'_>,
    own: &'a Vec<(String, String)>,
    op: &'a Op,
) -> Result<Operator<'a>, Ended> {
    proof! { broadcast use lemma_open_both; }
    Ok(match op {
        Op::Eq => Operator::Eq,
        Op::Lt => Operator::Lt,
        Op::Le => Operator::Le,
        Op::Gt => Operator::Gt,
        Op::Ge => Operator::Ge,
        Op::Prefix => Operator::Prefix,
        Op::Suffix => Operator::Suffix,
        Op::Contains => Operator::Contains,
        Op::Glob(wildcards) => Operator::Glob(word(g, wildcards)?),
        Op::Regex(dialect, flags, span) => {
            Operator::Regex(word(g, dialect)?, flags.as_str(), word(g, span)?)
        }
        Op::Word(of, part) => {
            let taken = name(g, of)?;
            match tokenizer(own, taken.as_str()) {
                Some(by) => Operator::Word(by, word(g, part)?),
                None => {
                    proof! { lemma_unknown(*g, named(renames_of(*own)), *of, taken); }
                    return Err(Ended::Lacks(match of {
                        // The answer names no tokenizer that there is.
                        Choice::Open(open) => {
                            proof! { broadcast use lemma_asks_open; }
                            Lacks::Fit(open.id.clone())
                        }
                        // Those that a module writes are known.
                        Choice::Set(_) => Lacks::Module,
                    }));
                }
            }
        }
        Op::Cidr => Operator::Cidr,
    })
}

/// A test's options, taken.
#[verus_spec(r =>
    requires
        cuts_well(named(renames_of(*own)), op_of(p.op)),
        are_open(*g, test_opens(test_of(*p))),
    ensures
        match r {
            Ok(r) => forall|e: Env| #[trigger] extends(e, given_by(*g)) ==> is_test(
                r,
                e,
                named(renames_of(*own)),
                test_of(*p),
            ),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn testing<'a>(
    g: &Given<'_>,
    own: &'a Vec<(String, String)>,
    p: &'a Test,
) -> Result<Testing<'a>, Ended> {
    proof! { broadcast use {lemma_open_both, lemma_open_none}; }
    let convert = match &p.convert {
        Some(to) => Some(word(g, to)?),
        None => None,
    };
    let by = Comparison {
        op: operator(g, own, &p.op)?,
        case: word(g, &p.case)?,
        convert,
    };
    Ok(Testing {
        by,
        matches: word(g, &p.matches)?,
        elements: word(g, &p.elements)?,
        negated: word(g, &p.negated)?,
        missing: word(g, &p.missing)?,
        both_missing: word(g, &p.both_missing)?,
    })
}

/// Whether one of some truth values is this one.
#[verus_spec(r =>
    ensures
        r == of@.contains(t),
)]
fn has(of: &Vec<Truth>, t: Truth) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != t,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let same = matches!(
            (of[i], t),
            (Truth::True, Truth::True)
                | (Truth::False, Truth::False)
                | (Truth::Unknown, Truth::Unknown)
        );
        if same {
            proof! { assert(of@[i as int] == t); }
            return true;
        }
        i += 1;
    }
    false
}

/// "False if one is false, else unknown if one is unknown, else true."
#[verus_spec(r =>
    ensures
        r == all(of@),
)]
pub(crate) fn every(of: &Vec<Truth>) -> Truth {
    if has(of, Truth::False) {
        Truth::False
    } else if has(of, Truth::Unknown) {
        Truth::Unknown
    } else {
        Truth::True
    }
}

/// "The mirror."
#[verus_spec(r =>
    ensures
        r == any(of@),
)]
pub(crate) fn some(of: &Vec<Truth>) -> Truth {
    if has(of, Truth::True) {
        Truth::True
    } else if has(of, Truth::Unknown) {
        Truth::Unknown
    } else {
        Truth::False
    }
}

verus! {

/// What an element function's own part gives for the element with this number.
pub open(crate) spec fn of_item(
    inner: spec_fn(int, Means) -> Fate<Means>,
    items: Seq<Means>,
) -> spec_fn(int) -> Fate<Means> {
    |i: int| inner(i, items[i])
}

/// `list_map`.
pub(crate) proof fn lemma_list_map(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        f is ListMap,
    ensures
        formal::function(e, f, args, inner) == match each(
            listed(args[0]).len(),
            of_item(inner, listed(args[0])),
        ) {
            Ok(made) => Ok(Means::List(formal::present(made))),
            Err(stop) => Err(stop),
        },
{
    reveal(formal::function);
    broadcast use each_same;

}

/// `list_filter`.
pub(crate) proof fn lemma_list_filter(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        f is ListFilter,
    ensures
        formal::function(e, f, args, inner) == match each(
            listed(args[0]).len(),
            of_item(inner, listed(args[0])),
        ) {
            Ok(said) => Ok(Means::List(formal::chosen(listed(args[0]), said))),
            Err(stop) => Err(stop),
        },
{
    reveal(formal::function);
    broadcast use each_same;

}

} // verus!
