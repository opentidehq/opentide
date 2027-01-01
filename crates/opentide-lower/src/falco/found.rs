//! What is written for a glob of Falco, and for a path of `pmatch`, finds what
//! the C library finds with it.
mod bits;
mod gathered;
mod paths;
mod plain;
mod rows;
mod shapes;
mod whole;
mod written;

use opentide_semantics::env::Env;
use opentide_semantics::module as means;
use opentide_semantics::regular::{Bit, is_row, lemma_regular, row_text, take};
use opentide_semantics::test::{compare, on_texts};
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::{Case, Wildcards};
use vstd::prelude::*;

use crate::falco::fnmatch::{fnmatch, is_under};
use crate::falco::globbed::{glob_regex, under_regex};
use crate::falco::meaning::{case_of, is_root, needs_a_regex, regex};
use crate::told;

verus! {

/// A regular expression of the parts of a language, asked of a whole text.
proof fn lemma_regex_compare(e: Env, own: Map<Text, Text>, of: Seq<Bit>, case: Case, s: Text)
    requires
        is_row(of),
        case is Exact || case is Ascii,
    ensures
        (compare(
            e,
            own,
            told::plain(regex("s"@), case),
            Value::Str(s),
            Value::Str(row_text(of)),
        ) is True) == take(of, case, s, 0, s.len() as int),
{
    reveal(on_texts);
    lemma_regular(of, case, s);
}

/// A glob that a module's globs read as `fnmatch` does is asked for as it is.
pub proof fn lemma_plain_glob(e: Env, own: Map<Text, Text>, p: Text, folds: bool, s: Text)
    requires
        !needs_a_regex(p),
    ensures
        (compare(
            e,
            own,
            told::plain(means::Op::Glob(means::Choice::Set(Wildcards::StarMark)), case_of(folds)),
            Value::Str(s),
            Value::Str(p),
        ) is True) == fnmatch(p, s, folds),
{
    reveal(on_texts);
    plain::lemma_plain(p, folds, s);
}

/// A glob that is written as a regular expression finds what `fnmatch` does.
pub proof fn lemma_glob_regex(e: Env, own: Map<Text, Text>, p: Text, folds: bool, s: Text)
    requires
        glob_regex(p, folds) is Some,
    ensures
        (compare(
            e,
            own,
            told::plain(regex("s"@), case_of(folds)),
            Value::Str(s),
            Value::Str(glob_regex(p, folds)->0),
        ) is True) == fnmatch(p, s, folds),
{
    let of = whole::glob_bits(p, folds, false);
    whole::lemma_glob(p, folds, false, s);
    assert(s.subrange(0, s.len() as int) =~= s);
    assert(take(of, case_of(folds), s, 0, s.len() as int) == fnmatch(p, s, folds));
    lemma_regex_compare(e, own, of, case_of(folds), s);
}

/// What is written for a path of `pmatch` takes the paths under it.
pub proof fn lemma_under_regex(e: Env, own: Map<Text, Text>, p: Text, s: Text)
    requires
        !is_root(p),
        under_regex(p) is Some,
    ensures
        (compare(
            e,
            own,
            told::plain(regex("s"@), Case::Exact),
            Value::Str(s),
            Value::Str(under_regex(p)->0),
        ) is True) == is_under(p, s),
{
    paths::lemma_under(p, s);
    lemma_regex_compare(e, own, paths::under_bits(p), Case::Exact, s);
}

} // verus!
