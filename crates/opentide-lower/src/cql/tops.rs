//! `top()` of the values of fields by how many events have them: LogScale counts exactly
//! "up to 0.75* maxMapSize items" and estimates past that (functions-top), so the module
//! counts both ways and shows the number that the page promises for that many values.
//!
//! Verus: pending #5245
use opentide_core::ByteSpan;

use super::{Flow, Lowerer};
use crate::esql::value::stored;
use crate::form::{Agg, Aggregate, Constant, Frame, Keys, Limit, Op, Order, Predicate, Term};
use crate::words::{Dir, MissingKey, OnEmpty, Place, Truth};

/// "guaranteed to be exact for up to 0.75 * maxMapSize items", 8192 "in live queries"
/// (functions-top).
const EXACT: i64 = 6144;

impl Lowerer<'_> {
    /// The rows of `top()` without `rest`, `sum` and `max`: the groups of `pairs`, those
    /// with the most events first, at most `limit`, each with its count under `column`.
    pub(super) fn top_counted(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        pairs: Vec<(String, Term)>,
        column: &str,
        limit: Limit<u32>,
    ) {
        let count = self.name("count");
        let estimate = self.name("estimate");
        let groups = self.name("groups");
        let counted = self.at(Aggregate::new(&count, Agg::Rows), at);
        let estimated = self.at(Aggregate::new(&estimate, Agg::Rows).estimate(None), at);
        self.node(flow, at, |plan| {
            plan.group(
                Keys::by(pairs, MissingKey::Drop),
                vec![counted, estimated],
                OnEmpty::None,
            )
        });
        let numbered = self.at(Aggregate::new(&groups, Agg::Rows), at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![numbered])
        });
        // By the exact counts, so that those shown are of the top at every size.
        let greatest = self.at(Term::field(&count, None), at);
        let order = Order(vec![(greatest, Dir::Desc.into(), Place::Last.into())]);
        self.node(flow, at, |plan| plan.keep(limit, Keys::None, order));
        let few = self.few(&groups, at);
        let any = self.at(Predicate::literal(Truth::True), at);
        let shown = Predicate::open(&self.profile.unknown("top_shown"), few, any);
        let shown = self.at(shown, at);
        self.node(flow, at, |plan| plan.filter(shown));
        let few = self.few(&groups, at);
        let exact = self.at(Term::field(&count, None), at);
        let other = self.at(Term::field(&estimate, None), at);
        let said = self.at(Term::choose(vec![(few, exact)], Some(other)), at);
        let set = vec![(stored(column), said)];
        self.node(flow, at, |plan| plan.map(set));
        self.node(flow, at, |plan| plan.without(vec![count, estimate, groups]));
    }

    /// That there are no more values than LogScale counts exactly.
    fn few(&self, groups: &str, at: ByteSpan) -> Predicate {
        let number = self.at(Term::field(groups, None), at);
        let most = self.at(Term::constant(Constant::Int(EXACT)), at);
        self.at(
            Predicate::test(number, Op::Le, vec![most], Truth::False),
            at,
        )
    }
}
