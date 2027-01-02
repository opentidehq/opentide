//! ES|QL (#4520): a pipeline of commands. Its profile is
//! `data/catalogs/esql/mir/`.
//!
//! It reads [`opentide_esql::reading`], plain data. The query's text gives the names of
//! boxes and of unnamed columns, and says whether two parts are written the same.
//!
//! Verus: proved in #5242

mod among;
#[cfg(verus_keep_ghost)]
mod among_proof;
mod arithmetic;
#[cfg(verus_keep_ghost)]
mod arithmetic_proof;
#[cfg(verus_keep_ghost)]
mod array_proof;
#[cfg(verus_keep_ghost)]
mod asked_proof;
mod branched;
mod call;
#[cfg(verus_keep_ghost)]
mod call_proof;
#[cfg(verus_keep_ghost)]
mod case_proof;
mod cased;
#[cfg(verus_keep_ghost)]
mod cased_proof;
#[cfg(verus_keep_ghost)]
mod chained_proof;
mod coded;
mod columns;
#[cfg(verus_keep_ghost)]
mod columns_proof;
mod compared;
#[cfg(verus_keep_ghost)]
mod compared_proof;
#[cfg(verus_keep_ghost)]
mod compared_said;
mod condition;
#[cfg(verus_keep_ghost)]
mod condition_proof;
mod dates;
#[cfg(verus_keep_ghost)]
mod dates_proof;
mod dedup;
mod doubted;
mod evaluated;
#[cfg(verus_keep_ghost)]
mod evaluated_proof;
mod expanded;
#[cfg(verus_keep_ghost)]
mod expanded_proof;
mod expr;
#[cfg(verus_keep_ghost)]
mod expr_proof;
mod filtered;
#[cfg(verus_keep_ghost)]
mod fits;
#[cfg(verus_keep_ghost)]
mod fits_call;
#[cfg(verus_keep_ghost)]
mod flags_proof;
mod forked;
#[cfg(verus_keep_ghost)]
mod forked_proof;
#[cfg(verus_keep_ghost)]
mod grok_proof;
mod grok_terms;
mod grokked;
#[cfg(verus_keep_ghost)]
mod homed_proof;
#[cfg(verus_keep_ghost)]
mod inline_proof;
#[cfg(verus_keep_ghost)]
mod joined_proof;
#[cfg(verus_keep_ghost)]
mod keyed_proof;
#[cfg(verus_keep_ghost)]
mod known_proof;
#[cfg(verus_keep_ghost)]
mod like_proof;
#[cfg(verus_keep_ghost)]
mod limited_proof;
mod lists;
#[cfg(verus_keep_ghost)]
mod lists_proof;
mod looked;
#[cfg(verus_keep_ghost)]
mod looked_proof;
mod matched;
#[cfg(verus_keep_ghost)]
mod matched_proof;
#[cfg(verus_keep_ghost)]
mod meaning;
#[cfg(verus_keep_ghost)]
mod meant_proof;
#[cfg(verus_keep_ghost)]
mod metadata_proof;
#[cfg(verus_keep_ghost)]
mod named_proof;
mod networks;
mod once;
#[cfg(verus_keep_ghost)]
mod once_proof;
#[cfg(verus_keep_ghost)]
mod ordered_proof;
mod others;
mod outline;
mod paired;
mod queried;
#[cfg(verus_keep_ghost)]
mod queried_found;
#[cfg(verus_keep_ghost)]
mod queried_meant;
#[cfg(verus_keep_ghost)]
mod queried_proof;
#[cfg(verus_keep_ghost)]
mod queried_told;
#[cfg(verus_keep_ghost)]
mod renamed_proof;
mod result;
mod rounded;
mod same;
mod settled;
#[cfg(verus_keep_ghost)]
mod several_proof;
mod sorted;
#[cfg(verus_keep_ghost)]
mod sorted_proof;
#[cfg(verus_keep_ghost)]
mod sorting_proof;
#[cfg(verus_keep_ghost)]
mod sorts_proof;
mod sources;
#[cfg(verus_keep_ghost)]
mod sources_proof;
#[cfg(verus_keep_ghost)]
mod staged;
#[cfg(verus_keep_ghost)]
mod stages;
mod stats;
mod stats_fixed;
mod stats_made;
mod stats_named;
mod stats_over;
#[cfg(verus_keep_ghost)]
mod stats_over_proof;
#[cfg(verus_keep_ghost)]
mod stats_proof;
#[cfg(verus_keep_ghost)]
mod stats_values;
mod stats_weighed;
#[cfg(verus_keep_ghost)]
mod stats_weighed_proof;
mod stats_whole;
mod steps;
#[cfg(verus_keep_ghost)]
mod tagged_proof;
mod texts;
#[cfg(verus_keep_ghost)]
mod texts_proof;
#[cfg(verus_keep_ghost)]
mod turned_proof;
mod united;
#[cfg(verus_keep_ghost)]
mod united_proof;
#[cfg(verus_keep_ghost)]
mod unsorted_proof;
pub(crate) mod value;
mod whole;
mod widened;
#[cfg(verus_keep_ghost)]
mod windowed_proof;

use std::sync::LazyLock;

use opentide_esql::reading::{self, Does, Query};
use vstd::prelude::*;

use self::expr::{Columns, Env, Lower};
#[cfg(verus_keep_ghost)]
use self::result::{Drafted, says_query, tree_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{From, Limit, Plan, under};
use crate::profile::Profile;
use crate::session::{Lowered, Refused, Session};

/// How many rows a query gives that states no `LIMIT`.
#[verus_verify]
const DEFAULT_ROWS: u32 = 1_000;
/// How many one gives at most.
#[verus_verify]
const MOST_ROWS: u32 = 10_000;
/// How many a `TS` with a `STATS` gives that states no `LIMIT`
/// (`esql.query.timeseries_result_truncation_default_size`).
#[verus_verify]
const DEFAULT_SERIES: u32 = 10_000;
/// How many one of those gives at most (`…_max_size`).
#[verus_verify]
const MOST_SERIES: u32 = 10_000_000;

/// What ES|QL means.
static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[
        opentide_dataset::text!("data/catalogs/esql/mir/answers.toml"),
        opentide_dataset::text!("data/catalogs/esql/mir/functions.toml"),
    ])
    .unwrap_or_else(|wrong| unreachable!("a test reads the profile: {wrong}"))
});

/// The profile of the language.
// unproved(library): std reads a profile when it is first asked for
#[must_use]
#[verus_verify(external_body)]
#[verus_spec(r => ensures r.says().language == "esql"@)]
pub fn profile() -> &'static Profile {
    &PROFILE
}

/// What is known of a query beside its text.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default)]
pub struct Context {
    /// The `LIMIT` the rule's platform puts after every query, one with a
    /// `LIMIT` of its own too. Elastic Security's is the rule's `max_signals`
    /// and one (Kibana 9.5: `<query> | limit <max_signals + 1>`). It stands in
    /// the place of the engine's own.
    pub limit: Option<u32>,
}

/// An ES|QL query as a module.
///
/// # Errors
///
/// When it does not parse, or is no query.
#[verus_spec(r =>
    ensures
        // It refuses only a text that does not parse or has no query, or says `Long`: of a text
        // that is too long, or where not even a box of the whole text can be sealed
        // (`session::whole`), which nothing here rules out.
        r matches Err(why) ==> tree_of(source@) is None || tree_of(source@) == Some(None::<Query>)
            || why is Long,
        tree_of(source@) is None || tree_of(source@) == Some(None::<Query>) ==> r is Err,
        tree_of(source@) matches Some(Some(of)) ==> {
            &&& source.len() > i32::MAX ==> r == Err::<Lowered, Refused>(Refused::Long)
            &&& r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> exists|d: Drafted<'_>| #[trigger]
                says_query(it.module@, source@, context, of, d)
        },
)]
pub fn lower(source: &str, context: Context) -> Result<Lowered, Refused> {
    let Some(query) = parsed(source)? else {
        return Err(Refused::Empty);
    };
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let mut s = Session::new(profile(), source);
    outline::told(&mut s, source, &query);
    let ecs = if query.main.steps.is_empty() {
        false
    } else {
        match &query.main.steps[0].does {
            Does::From(of) => of.subqueries.is_empty() && sources::holds_ecs(&of.indices),
            _ => false,
        }
    };
    let asked = match context.limit {
        Some(most) => most,
        None => DEFAULT_ROWS,
    };
    let mut lower = Lower {
        s,
        text: source,
        names: &query.names,
        env: Env {
            columns: Columns(Vec::new()),
            open: false,
            ecs,
            clock: false,
            series: false,
        },
        aggs: None,
        named: 0,
        narrow: false,
        carried: Vec::new(),
        // No more than any query gives: a `SORT` that is left out for a greater cut than the one
        // at the end would be lost.
        last_cut: if asked < MOST_ROWS { asked } else { MOST_ROWS },
    };
    proof_decl! { let ghost first = lower; }
    let main = lower.whole(&query, context);
    proof_decl! {
        let ghost now = lower;
        let ghost rows = main.formal();
    }
    // The result has these under the query's own names.
    let main = lower.named_result(main);
    proof_decl! { let ghost named = main.formal(); }
    // The text is that of the whole query, in every part of it.
    lower.text = source;
    let main = lower.settings(main, query.settings.as_slice());
    proof_decl! { let ghost node = main.formal(); }
    if lower.narrow {
        lower.s.bound(
            "integer",
            Limit::by(From::Engine, i32::MAX as u32),
            "Elasticsearch gives null for a result of `integer` numbers past 32 bits; the module's numbers have 64.",
        );
    }
    let r = lower.s.finish_boxing(main);
    proof! {
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 {
            let d = Drafted { first, now, rows, named, node };
            assert(says_query(r->Ok_0.module@, source@, context, query, d));
        }
    }
    r
}

/// The tree of a text: `None` where it has no query.
// unproved(library): `opentide_esql::reading` reads a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(query) => tree_of(source@) == Some(query),
            Err(_) => tree_of(source@) is None,
        },
)]
fn parsed(source: &str) -> Result<Option<Query>, Refused> {
    reading::read(source).map_err(|unread| Refused::Syntax(Some(unread.at), unread.says))
}

// unproved(no-promise): what it says of the place decides only which of two plans that
// mean the same is made, and both are proved.
#[verus_verify(external_body)]
fn plan_is_at(plan: &Plan) -> bool {
    under(plan.draft(), "at").is_some()
}

#[cfg(test)]
mod tests {
    use super::expr::ecs_ty;
    use super::profile;
    use super::value::{Ty, address, number};
    use crate::form::{Constant, Term};
    use crate::profile::{Given, Lowers};
    use crate::told::filled::{is_tidy, is_tidy_test};
    use opentide_mir::Kind;

    /// What the proof takes of the profile's data (`fits::rows_hold`).
    #[test]
    fn each_row_that_is_a_term_or_a_test_is_tidy_and_takes_nothing() {
        for (of, name, row) in profile().rows() {
            let tidy = match &row.lowers {
                Lowers::Term(template) => is_tidy(template),
                Lowers::Test(template) => is_tidy_test(template),
                _ => continue,
            };
            assert!(tidy, "{of} {name}");
            assert!(row.takes.is_empty() && row.absent.is_none(), "{of} {name}");
        }
        for operator in ["neg", "mod"] {
            let written = profile()
                .rows()
                .any(|(of, name, _)| of == "operator" && name == operator);
            assert!(written, "operator {operator}");
            // What `call::rows` claims of these two (`fits_call::plain_operator`).
            let row = profile().row("operator", operator).expect("a row");
            assert!(matches!(row.lowers, Lowers::Term(_)), "operator {operator}");
            let given: Vec<Given> = (0..if operator == "neg" { 1 } else { 2 })
                .map(|_| Given {
                    term: Term::field("a", None),
                    test: None,
                })
                .collect();
            let filled = row.fill(&given).expect("each hole is filled");
            let Kind::Object(members) = &filled.kind else {
                panic!("operator {operator} is an object");
            };
            let keys: Vec<&str> = members.iter().map(|(key, _)| key.as_str()).collect();
            assert!(keys.starts_with(&["call", "args"]), "{keys:?}");
            for key in ["row", "const", "field", "bool"] {
                assert!(!keys.contains(&key), "operator {operator}: {keys:?}");
            }
        }
    }

    /// What `value::address` is taken to give of a text (`address_of`).
    #[test]
    fn an_address_is_the_one_elasticsearch_holds() {
        assert_eq!(address("10.0.0.1").as_deref(), Some("10.0.0.1"));
        assert_eq!(address("2001:DB8::1").as_deref(), Some("2001:DB8::1"));
        assert_eq!(address("::ffff:1.2.3.4").as_deref(), Some("1.2.3.4"));
        assert_eq!(address("10.0.0.0/8"), None);
        assert_eq!(address("host"), None);
    }

    /// What `value::number` is taken to read.
    #[test]
    fn a_number_is_an_int_a_long_a_double_or_none() {
        assert!(matches!(number("5"), Some((Constant::Int(5), Ty::Int))));
        assert!(matches!(
            number("3000000000"),
            Some((Constant::Int(3_000_000_000), Ty::Long))
        ));
        assert!(matches!(
            number("-2147483648"),
            Some((Constant::Int(-2_147_483_648), Ty::Int))
        ));
        assert!(
            matches!(number("1.5"), Some((Constant::Real(x), Ty::Double)) if x.to_bits() == 1.5_f64.to_bits())
        );
        assert!(number("9223372036854775808").is_none());
        assert!(number("1e999").is_none());
    }

    /// What `expr::ecs_ty` is taken to say of a name.
    #[test]
    fn a_name_has_the_type_that_ecs_gives_it() {
        assert_eq!(ecs_ty("process.pid"), Ty::Long);
        assert_eq!(ecs_ty("process.name"), Ty::Text);
        assert_eq!(ecs_ty("no.such.field"), Ty::Unknown);
    }
}
