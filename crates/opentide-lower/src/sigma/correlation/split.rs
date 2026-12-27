//! A row for each element of a key or of a counted value that holds several.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value as Means};
use vstd::prelude::*;

use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::given::rows::{alike_read, reads_term};
use crate::form::{Plan, Term, Value as _, text};
#[cfg(verus_keep_ghost)]
use crate::made::{each as each_json, says_plan, says_term, written};
#[cfg(verus_keep_ghost)]
use crate::told::windowed::reads_row;
use crate::words::{Case, DropKeep, Kind, Maps};
#[cfg(verus_keep_ghost)]
use rows::{Part, called_each, lemma_node, lemma_several, one_more, several_read, splits_one};

/// The proof that these rows are right.
#[cfg(verus_keep_ghost)]
pub(super) mod rows;

/// A value that is compared as a key, or each different element of it in a list. `alone` is the
/// value as the only one, where a list of several is none.
#[verus_spec(r =>
    ensures
        forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) && reads_term(w, alone, alike_read(w.env, says))
                ==> reads_term(w, r, several_read(w.env, says)),
)]
pub(super) fn several(of: &Term, alone: Term) -> Term {
    let plain = each_as_text(of);
    let second = each_as_text(of);
    let options = vec![("lists", text("each")), ("case", Case::Ascii.json())];
    let inner = vec![second];
    proof_decl! {
        let ghost given = written(options@);
        let ghost args = inner@;
    }
    let lower = Term::call_with("lower", inner, options);
    let why = unknown("key_case");
    proof_decl! { let ghost (first, small) = (plain.formal(), lower.formal()); }
    let every = Term::open(&why, plain, lower);
    let all = vec![every];
    proof_decl! { let ghost listed = all@; }
    let different = Term::call("list_distinct", all);
    let which = unknown("key_lists");
    proof_decl! { let ghost (one, other) = (different, alone); }
    let r = Term::open(&which, different, alone);
    proof! {
        assert(given =~= seq![
            ("lists"@, formal::Json::Str("each"@)),
            ("case"@, Case::Ascii.formal()),
        ]);
        assert(each_json(args)->List_0 =~= seq![args[0].formal()]);
        assert forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) && reads_term(w, alone, alike_read(w.env, says))
                implies reads_term(w, r, several_read(w.env, says)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies reads_row(
                w,
                x,
                several_read(w.env, says),
            ) by {
                lemma_several(
                    w,
                    (why, which),
                    of.formal(),
                    (first, args[0].formal(), small),
                    (listed, one, other),
                    says,
                    x,
                );
            }
        }
    }
    r
}

/// Each element of a value as a text.
#[verus_spec(r =>
    ensures
        r.formal() == called_each(
            "cast"@,
            of.formal(),
            seq![("to"@, Kind::Str.formal())],
        ),
)]
fn each_as_text(of: &Term) -> Term {
    let args = vec![of.again()];
    let options = vec![("lists", text("each")), ("to", Kind::Str.json())];
    proof_decl! { let ghost (all, given) = (args@, written(options@)); }
    let r = Term::call_with("cast", args, options);
    proof! {
        assert(each_json(all)->List_0 =~= seq![of.formal()]);
        assert(given =~= seq![
            ("lists"@, formal::Json::Str("each"@)),
            ("to"@, Kind::Str.formal()),
        ]);
        assert(r.formal()->Object_0 =~= called_each(
            "cast"@,
            of.formal(),
            seq![("to"@, Kind::Str.formal())],
        )->Object_0);
    }
    r
}

/// A row for each element of a column, or the row as it is where there is none. `index` is a column
/// that numbers them.
#[verus_spec(r =>
    ensures
        one_more(
            plan.formal(),
            r.formal(),
            Part {
                column: column@,
                index: match index {
                    Some(name) => Some(name@),
                    None => None,
                },
            },
        ),
)]
pub(super) fn by_element(plan: Plan, column: &str, index: Option<&str>) -> Plan {
    let columns = vec![(column.to_owned(), column.to_owned())];
    proof_decl! {
        let ghost from = plan.formal();
        let ghost of = columns@;
    }
    let (missing, empty) = (DropKeep::Keep, DropKeep::Keep);
    let r = match index {
        Some(name) => plan.expand_numbered(columns, name, missing, empty, Maps::One),
        None => plan.expand(columns, missing, empty, Maps::One),
    };
    proof! {
        let part = Part {
            column: column@,
            index: match index {
                Some(name) => Some(name@),
                None => None,
            },
        };
        let mid = match part.index {
            Some(name) => seq![("index"@, formal::Json::Str(name))],
            None => Seq::empty(),
        };
        let first = seq![("input"@, from), ("columns"@, crate::made::nodes::each_two(of))];
        let last = seq![
            ("missing"@, DropKeep::Keep.formal()),
            ("empty"@, DropKeep::Keep.formal()),
            ("maps"@, Maps::One.formal()),
        ];
        match index {
            Some(name) => {
                assert(first + mid + last =~= seq![
                    ("input"@, from),
                    ("columns"@, crate::made::nodes::each_two(of)),
                    ("index"@, formal::Json::Str(name@)),
                    ("missing"@, DropKeep::Keep.formal()),
                    ("empty"@, DropKeep::Keep.formal()),
                    ("maps"@, Maps::One.formal()),
                ]);
            },
            None => {
                assert(first + mid + last =~= seq![
                    ("input"@, from),
                    ("columns"@, crate::made::nodes::each_two(of)),
                    ("missing"@, DropKeep::Keep.formal()),
                    ("empty"@, DropKeep::Keep.formal()),
                    ("maps"@, Maps::One.formal()),
                ]);
            },
        }
        assert(crate::made::nodes::is_node(r.formal(), "expand"@, first + mid + last));
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies exists|
            q: means::Plan,
        | #[trigger] says_plan(from, q) && splits_one(q, p, part) by {
            lemma_node(r.formal(), from, of, part, p);
        }
    }
    r
}
