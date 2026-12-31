//! ES|QL (#4520): a pipeline of commands. Its profile is
//! `data/catalogs/esql/mir/`.
//!
//! It reads [`opentide_esql::reading`], plain data. The query's text gives the names of
//! boxes and of unnamed columns, and says whether two parts are written the same.
//!
//! Verus: pending #5242

mod among;
#[cfg(verus_keep_ghost)]
mod among_proof;
mod arithmetic;
#[cfg(verus_keep_ghost)]
mod arithmetic_proof;
#[cfg(verus_keep_ghost)]
mod array_proof;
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
mod evaluated;
#[cfg(verus_keep_ghost)]
mod evaluated_proof;
mod expr;
#[cfg(verus_keep_ghost)]
mod expr_proof;
mod filtered;
#[cfg(verus_keep_ghost)]
mod fits;
#[cfg(verus_keep_ghost)]
mod fits_call;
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
mod matched;
#[cfg(verus_keep_ghost)]
mod matched_proof;
#[cfg(verus_keep_ghost)]
mod meaning;
mod once;
#[cfg(verus_keep_ghost)]
mod once_proof;
#[cfg(verus_keep_ghost)]
mod ordered_proof;
mod others;
mod outline;
#[cfg(verus_keep_ghost)]
mod renamed_proof;
mod rounded;
mod same;
mod sorted;
#[cfg(verus_keep_ghost)]
mod sorted_proof;
#[cfg(verus_keep_ghost)]
mod sorting_proof;
#[cfg(verus_keep_ghost)]
mod sorts_proof;
mod sources;
#[cfg(verus_keep_ghost)]
mod staged;
#[cfg(verus_keep_ghost)]
mod stages;
mod stats;
mod stats_made;
#[cfg(verus_keep_ghost)]
mod stats_proof;
#[cfg(verus_keep_ghost)]
mod stats_values;
mod stats_whole;
mod texts;
#[cfg(verus_keep_ghost)]
mod texts_proof;
#[cfg(verus_keep_ghost)]
mod turned_proof;
pub(crate) mod value;
mod widened;

use std::sync::LazyLock;

use opentide_esql::reading::{self, Does, Pipeline, Says, Step};
use vstd::prelude::*;

use self::expr::{Env, Lower, Stands};
use self::sorted::Pipe;
use self::value::stored;
use crate::form::{Argument, Boxed, From, Keys, Limit, Order, Plan, Term, Why, under};
use crate::profile::Profile;
use crate::session::{Lowered, Refused, Session};
use crate::words::{BoxRows, DropKeep, Maps, MissingKey};

/// How many rows a query gives that states no `LIMIT`.
#[verus_verify]
const DEFAULT_ROWS: u32 = 1_000;
/// How many one gives at most.
#[verus_verify]
const MOST_ROWS: u32 = 10_000;

/// What ES|QL means.
static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[
        opentide_dataset::text!("data/catalogs/esql/mir/answers.toml"),
        opentide_dataset::text!("data/catalogs/esql/mir/functions.toml"),
    ])
    .unwrap_or_else(|wrong| unreachable!("a test reads the profile: {wrong}"))
});

/// The profile of the language.
#[must_use]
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
// unproved(pending #5242)
pub fn lower(source: &str, context: Context) -> Result<Lowered, Refused> {
    let query = match reading::read(source) {
        Err(unread) => return Err(Refused::Syntax(Some(unread.at), unread.says)),
        Ok(None) => return Err(Refused::Empty),
        Ok(Some(query)) => query,
    };
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let mut s = Session::new(profile(), source);
    outline::told(&mut s, source);
    let ecs = match query.main.steps.first().map(|step| &step.does) {
        Some(Does::From(of)) if of.subqueries.is_empty() => {
            opentide_ecs::indices_are_ecs(&of.indices)
        }
        _ => false,
    };
    let mut lower = Lower {
        s,
        text: source,
        names: &query.names,
        env: Env {
            ecs,
            ..Env::default()
        },
        aggs: None,
        named: 0,
        narrow: false,
        carried: Vec::new(),
        last_cut: context.limit.unwrap_or(DEFAULT_ROWS),
    };
    let mut pipe = Pipe::default();
    let main = lower.pipeline(&query.main, None, &mut pipe);
    let main = lower.cut(main, &query, &mut pipe, context);
    // The result has these under the query's own names.
    let mut shown: Vec<(String, Term)> = Vec::new();
    for (name, column) in lower.env.columns.list() {
        if column.stored != stored(name) {
            shown.push((stored(name), Term::field(&column.stored, None)));
        }
    }
    shown.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let main = if shown.is_empty() {
        main
    } else {
        main.map(shown)
    };
    // A setting changes what the whole query means.
    let main = query.settings.iter().fold(main, |main, set| {
        let args = vec![Argument::Of(Term::text(&lower.of(*set)))];
        Plan::boxed(
            Boxed::new("SET", Why::Unsupported, args),
            vec![main],
            BoxRows::Any,
        )
        .at(*set, &[])
    });
    if lower.narrow {
        lower.s.bound(
            "integer",
            Limit::by(From::Engine, i32::MAX.unsigned_abs()),
            "Elasticsearch gives null for a result of `integer` numbers past 32 bits; the module's numbers have 64.",
        );
    }
    lower.s.finish_boxing(main)
}

impl Lower<'_> {
    /// Commands one after another. The first is the source, where no plan is
    /// given.
    // unproved(pending #5242)
    pub(super) fn pipeline(&mut self, of: &Pipeline, input: Option<Plan>, pipe: &mut Pipe) -> Plan {
        let mut plan = input;
        for (n, step) in of.steps.iter().enumerate() {
            let rest = of.steps.get(n + 1..).unwrap_or_default();
            let made = match plan.take() {
                None => self.source(step, pipe),
                Some(plan) => self.command(plan, step, rest, pipe),
            };
            let made = made.at(self.s.place(step.at), self.s.via());
            plan = Some(self.s.eased(made));
        }
        plan.unwrap_or_else(|| Plan::values(Vec::new(), Vec::new()))
    }

    // unproved(pending #5242)
    fn command(&mut self, plan: Plan, step: &Step, rest: &[Step], pipe: &mut Pipe) -> Plan {
        match &step.does {
            Does::Where(condition) => self.where_stage(plan, condition),
            Does::Eval(fields) => self.eval(plan, step.at, fields, "eval"),
            Does::Keep(patterns) => self.keep_columns(plan, step.at, patterns),
            Does::Drop(patterns) => self.drop_columns(plan, step.at, patterns),
            Does::Rename(clauses) => self.rename(plan, step.at, clauses),
            Does::Sort(keys) => self.sort(plan, step.at, keys, rest, pipe),
            Does::Limit(count, keys) => self.limit(plan, count, keys, pipe),
            Does::Stats(of) => {
                self.carried.clear();
                pipe.order.clear();
                let again = plan.again();
                let made = if of.is_inline {
                    self.inline_stats(plan, of, step.at)
                } else {
                    self.stats(plan, of, step.at)
                };
                if !of.is_inline {
                    let alone = of.by.is_empty();
                    pipe.most = alone.then_some(1).or(pipe.most.filter(|_| false));
                }
                made.unwrap_or_else(|| {
                    self.env = Env {
                        open: true,
                        ..Env::default()
                    };
                    let name = if of.is_inline {
                        "inline stats"
                    } else {
                        "stats"
                    };
                    let fields = of.gives.iter().chain(&of.by);
                    let args = self.texts(fields.map(|field| field.at));
                    self.boxed_stage(step.at, name, args, BoxRows::Any, vec![again], None)
                })
            }
            Does::Expand(of) => {
                pipe.most = None;
                let Says::Name(Some(column)) = &of.says else {
                    let args = vec![Argument::Of(self.value(of, Stands::default()).term)];
                    let inputs = vec![plan];
                    return self.boxed_stage(
                        step.at,
                        "mv_expand",
                        args,
                        BoxRows::Any,
                        inputs,
                        None,
                    );
                };
                let mut of = self.env.column(column);
                let own = stored(column);
                let plan = plan.expand(
                    vec![(of.stored.clone(), own.clone())],
                    DropKeep::Keep,
                    DropKeep::Keep,
                    Maps::One,
                );
                of.stored = own;
                of.one = true;
                self.env.columns.insert(column.clone(), of);
                plan
            }
            Does::Grok(of) => self.grok(plan, step.at, of),
            Does::Fork(branches) => self.fork(plan, branches, pipe),
            Does::Join(of) => {
                pipe.most = None;
                self.lookup(plan, step.at, of, rest)
            }
            Does::Dedup if !self.env.open => {
                let mut columns: Vec<_> = self.env.columns.list().iter().map(|(_, c)| c).collect();
                columns.sort_unstable_by(|a, b| a.stored.cmp(&b.stored));
                let keys = columns
                    .iter()
                    .map(|c| Term::field(&c.stored, None))
                    .collect();
                plan.keep(
                    Limit::by(From::Engine, 1),
                    Keys::by(keys, MissingKey::Same),
                    Order::default(),
                )
            }
            Does::Dedup => {
                let set = Some(Vec::new());
                self.boxed_stage(step.at, "dedup", Vec::new(), BoxRows::Some, vec![plan], set)
            }
            Does::Other(of) => self.other(plan, step.at, of, pipe),
            // What is too deep to read; a source stands only first.
            Does::Deep | Does::From(_) | Does::Row(_) => {
                pipe.most = None;
                pipe.order.clear();
                self.carried.clear();
                self.env = Env {
                    open: true,
                    ..Env::default()
                };
                self.unread(step.at, vec![plan])
            }
        }
    }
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
