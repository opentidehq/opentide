//! The module of a query with its exclusions (`specs/mir.md`, "Lowering"; #4741).
//!
//! The exclusion compiler that deploy calls writes the entries into the query, and a
//! language lowers what it wrote as it lowers any query, so an entry means what the
//! platform makes of it. What is left to do is here, on the module: the text that was
//! lowered is not the author's. [`named`] gives the author's parts their places in the
//! author's query, and gives what an entry adds the entry's name in place of one.
//!
//! It changes no meaning. Places, `via` and the `from` of a filter have none, and the
//! one filter that a language of expressions makes of `(Q) AND NOT (E)` becomes two:
//! the rows of `Q`, and of these the ones `E` does not hold for. That is the same
//! rows, for a filter keeps those whose test is true, and `all` is true when each of
//! its parts is. It is done only where the entries' part cannot fail the run, since
//! the second filter does not read the rows that the first one drops.
//!
//! Proved with Verus ([`named`]): of a module whose plans can be taken apart
//! (`opentide_mir::comes_apart`), each plan gives, in every admitted world, the rows it
//! gave, and the module's tokenizers, which they read, stay. [`Named::same_rows`] says
//! whether a module is one.
//!
//! What deploy writes beside a query and not in it is added to the module by
//! `filters`, whose head says what is proved of that.

use opentide_core::ByteSpan;
use opentide_core::stitched::Piece;
use opentide_mir::{Checked, Problem, comes_apart};
#[cfg(verus_keep_ghost)]
use opentide_mir::{is_form, json};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, is_plain};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
use vstd::prelude::*;

use crate::form::copy;
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_module, module_says};
use crate::session::{LeftOut, Lowered};
use naming::Of;
#[cfg(verus_keep_ghost)]
use related::{rest_stays, same_rows, stays, theorem_related};

#[cfg(verus_keep_ghost)]
pub(crate) mod apart;
pub(crate) mod filters;
mod naming;
#[cfg(verus_keep_ghost)]
mod noted;
#[cfg(verus_keep_ghost)]
pub(crate) mod related;
#[cfg(verus_keep_ghost)]
mod rows;

pub use filters::{excepted, filtered};

/// An exclusion, as `via` names it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// Its name.
    pub name: String,
    /// Its home: `rule`, or `workspace` for one of `exclusions.toml`.
    pub home: String,
}

/// Whose each part of a compiled query is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy)]
pub struct Added<'a> {
    /// The pieces of the query that was lowered.
    pub pieces: &'a [Piece],
    /// The exclusions, by the numbers the pieces have for them.
    pub entries: &'a [Entry],
}

/// A query's module that names its exclusions.
#[verus_verify]
pub struct Named {
    /// The module, its places in the author's query. What it does not have of the
    /// query is the author's too.
    pub lowered: Lowered,
    /// What it does not have of an exclusion: the entry's name, and why.
    pub left_out: Vec<(String, &'static str)>,
    /// Whether it is proved that its plans give the rows they gave before the naming: they
    /// are filters over what is read, whose tests are answered alike wherever they stand.
    pub same_rows: bool,
}

verus! {

/// The form of a module is plain, and has its plans by their names.
proof fn lemma_plans(j: formal::Json, m: Module)
    requires
        is_form(j, m),
    ensures
        is_plain(j),
        get(j, "plans"@) matches Some(formal::Json::Object(plans)) && module_says(m, plans),
{
    reveal(is_form);
    reveal(form::module_of);
    let plans = get(j, "plans"@)->0->Object_0;
    lemma_module(j, plans, m);
}

/// What stays as it is in the form of a module is read as it was.
proof fn lemma_rest(a: formal::Json, b: formal::Json, m: Module, n: Module)
    requires
        is_form(a, m),
        is_form(b, n),
        rest_stays(a, b),
    ensures
        n == (Module { plans: n.plans, bounds: n.bounds, alert: n.alert, ..m }),
{
    reveal(is_form);
    reveal(form::module_of);
    assert(stays("language"@) && stays("profile"@) && stays("once"@) && stays("tokenizers"@)
        && stays("context"@));
}

} // verus!

/// The module `lowered` of a query that `added` describes, with each exclusion by
/// its name and every place in the author's query.
///
/// # Errors
///
/// When the module does not check: a bug here, never the query's.
#[verus_spec(r =>
    ensures
        r matches Ok(it) ==> {
            let (m, n) = (lowered.module@, it.lowered.module@);
            &&& n == Module { plans: n.plans, bounds: n.bounds, alert: n.alert, ..m }
            &&& it.same_rows ==> same_rows(m, n)
        },
)]
pub fn named(lowered: Lowered, added: &Added<'_>) -> Result<Named, String> {
    let same_rows = comes_apart(&lowered.module);
    let module = match Checked::of(added.module(copy(lowered.module.json()))) {
        Ok(module) => module,
        Err(problems) => return Err(unchecked(&problems)),
    };
    proof! {
        let (a, b) = (lowered.module.form(), module.form());
        lemma_plans(a, lowered.module@);
        lemma_plans(b, module@);
        lemma_rest(a, b, lowered.module@, module@);
        if same_rows {
            theorem_related(a, b, lowered.module@, module@);
        }
    }
    let mut of_query: Vec<LeftOut> = Vec::new();
    let mut of_entries: Vec<(String, &'static str)> = Vec::new();
    for LeftOut { at, because } in lowered.left_out {
        let of = added.owner(at.start, at.end);
        if let Of::Query(start, end) = of {
            of_query.push(LeftOut {
                at: ByteSpan { start, end },
                because,
            });
            continue;
        }
        for n in of.entries().unwrap_or_default() {
            if n < added.entries.len() {
                of_entries.push((added.entries[n].name.clone(), because));
            }
        }
    }
    Ok(Named {
        lowered: Lowered {
            module,
            left_out: of_query,
            gave_up: lowered.gave_up,
            mended: lowered.mended,
            as_drafted: false,
            unread: lowered.unread,
            large: lowered.large,
            guessed: lowered.guessed,
        },
        left_out: of_entries,
        same_rows,
    })
}

/// What a module that does not check says.
// unproved(no-promise): the words of a bug
#[verus_spec]
fn unchecked(problems: &[Problem]) -> String {
    let Some(one) = problems.first() else {
        return "it is not well formed".to_owned();
    };
    let mut words = one.says.to_owned();
    if let Some(name) = &one.name {
        words.push(' ');
        words.push_str(name);
    }
    words
}

#[cfg(test)]
mod tests {
    use opentide_core::stitched::Whose;

    use super::*;

    /// A module that does not check is refused with its first problem, and the name it is
    /// about.
    #[test]
    fn a_module_that_does_not_check_says_its_first_problem() {
        let problem = |says, name: Option<&str>| Problem {
            at: 3,
            says,
            name: name.map(str::to_owned),
        };
        assert_eq!(unchecked(&[]), "it is not well formed");
        assert_eq!(
            unchecked(&[problem("a test is missing", None)]),
            "a test is missing"
        );
        assert_eq!(
            unchecked(&[
                problem("a plan is not named", Some("main")),
                problem("a test is missing", None),
            ]),
            "a plan is not named main"
        );
    }

    /// The module of `a AND NOT b`, `b` an entry's that reads its field as a number.
    fn module(on_fail: &str) -> String {
        named_module(on_fail, "main", "")
    }

    /// The same of a plan with this name, beside others.
    fn named_module(on_fail: &str, plan: &str, others: &str) -> String {
        let test = r#"{"test":{"call":"cast","args":[{"field":"b"}],"to":"int","on_fail":ON},
            "op":"eq","values":[{"const":2}],"missing":false,"at":[10,11]}"#;
        let named = without(&test.replace("ON", on_fail), plan, others);
        assert_eq!(named.left_out, [("e".to_owned(), "the entry's")]);
        assert_eq!(named.lowered.left_out.len(), 1);
        assert_eq!(named.lowered.left_out[0].at, ByteSpan::new(0, 1));
        named.lowered.module.write()
    }

    /// The module of `a AND NOT b`, `b` an entry's that asks `test`.
    fn without(test: &str, plan: &str, others: &str) -> Named {
        let query = r#"{"mir":"1.0","language":"test","profile":"test/1","plans":{OTHERS"PLAN":{
            "node":"filter","input":{"node":"source","name":"events"},"where":{"all":[
                {"test":{"field":"a"},"op":"eq","values":[{"const":1}],"missing":false,"at":[1,2]},
                {"not":TEST,"at":[5,12]}
            ],"at":[0,12]}}},"alert":null}"#
            .replace("OTHERS", others)
            .replace("PLAN", plan)
            .replace("TEST", test);
        let piece = |start, end, of| Piece { start, end, of };
        let added = Added {
            pieces: &[piece(1, 2, Whose::Query(0)), piece(10, 11, Whose::Entry(0))],
            entries: &[Entry {
                name: "e".to_owned(),
                home: "rule".to_owned(),
            }],
        };
        let lowered = Lowered {
            module: opentide_mir::read(&query).unwrap_or_else(|wrong| panic!("{wrong:?}: {query}")),
            left_out: vec![
                LeftOut {
                    at: ByteSpan::new(1, 2),
                    because: "the query's",
                },
                LeftOut {
                    at: ByteSpan::new(10, 11),
                    because: "the entry's",
                },
            ],
            gave_up: None,
            mended: Vec::new(),
            as_drafted: true,
            unread: Vec::new(),
            large: Vec::new(),
            guessed: Vec::new(),
        };
        named(lowered, &added).unwrap()
    }

    /// A test that can fail the run is not moved behind the query's, which would keep
    /// rows from it.
    #[test]
    fn a_filter_is_split_only_when_no_part_can_fail_the_run() {
        let split = module("\"missing\"");
        assert_eq!(split.matches("\"node\":\"filter\"").count(), 2, "{split}");
        assert_eq!(split.matches("\"from\":\"rule\"").count(), 1, "{split}");
        let whole = module("\"error\"");
        assert_eq!(whole.matches("\"node\":\"filter\"").count(), 1, "{whole}");
        // An option that may be any of its values may be this one.
        let open = module(r#"{"open":"any","id":"x","reason":"y"}"#);
        assert_eq!(open.matches("\"node\":\"filter\"").count(), 1, "{open}");
        for module in [split, whole] {
            assert!(module.contains("exclusion::e"), "{module}");
            assert!(!module.contains("[10,11]"), "{module}");
        }
    }

    /// What may stop the run, or turn the rule off, wherever it stands in a test.
    #[test]
    fn a_test_that_may_stop_the_run_is_found_wherever_it_stands() {
        let filters = |test: &str| {
            let module = without(test, "main", "").lowered.module.write();
            module.matches("\"where\"").count()
        };
        let kept = |past: &str| {
            r#"{"test":{"scalar":{"node":"keep","input":{"node":"source","name":"t"},"n":5,
                "per":[],"order":[],"ties":"pick","past":PAST},"column":"c"},"op":"eq",
                "values":[{"const":2}],"missing":false,"at":[10,11]}"#
                .replace("PAST", past)
        };
        assert_eq!(filters(&kept("\"cut\"")), 2);
        assert_eq!(filters(&kept("\"off\"")), 1);
        assert_eq!(filters(&kept("\"fail\"")), 1);

        let asked = |more: &str| {
            r#"{"test":{"box":"b","args":[{"field":"b"}],"why":"unresolved"MORE},"op":"eq",
                "values":[{"const":2}],"missing":false,"at":[10,11]}"#
                .replace("MORE", more)
        };
        assert_eq!(filters(&asked(r#","on_failure":"missing""#)), 2);
        assert_eq!(filters(&asked("")), 1);

        let cast = |on_fail: &str| {
            r#"{"test":{"call":"cast","args":[{"field":"b"}],"to":"int","on_fail":"ON"},
                "op":"eq","values":[{"const":2}],"missing":false,"at":[10,11]}"#
                .replace("ON", on_fail)
        };
        let either =
            |on_fail: &str| format!(r#"{{"any":[{},{}]}}"#, cast("missing"), cast(on_fail));
        assert_eq!(filters(&either("missing")), 2);
        assert_eq!(filters(&either("error")), 1);
    }

    /// A part within one that has the exclusion's name does not have it again, and the
    /// name stands before what `via` said already.
    #[test]
    fn a_name_stands_once_and_first() {
        let test = r#"{"test":{"field":"b","via":[{"name":"macro::m","definition":"d"}]},"op":"eq",
            "values":[{"const":2}],"missing":false,"at":[10,11],"via":[VIA]}"#;
        let of = |via: &str| {
            without(&test.replace("VIA", via), "main", "")
                .lowered
                .module
                .write()
        };
        let ours = r#"{"name":"exclusion::e","definition":"rule"}"#;
        let theirs = r#"{"name":"macro::n","definition":"d"}"#;
        let module = of(theirs);
        assert!(
            module.contains(&format!(r#""via":[{ours},{theirs}]"#)),
            "{module}"
        );
        let again = of(&format!("{ours},{theirs}"));
        assert_eq!(again, module);
    }

    /// The names of plans are no keys of the module: one may be called as a key that holds
    /// data, or a place.
    #[test]
    fn a_plan_may_have_any_name() {
        for name in ["empty", "at", "via"] {
            let main = format!(r#""main":{{"node":"ref","plan":"{name}"}},"#);
            let module = named_module("\"missing\"", name, &main);
            assert_eq!(module.matches("\"node\":\"filter\"").count(), 2, "{module}");
            assert!(module.contains("exclusion::e"), "{module}");
            assert!(!module.contains("[10,11]"), "{module}");
        }
    }
}
