//! The values of calls that are filters or values: the stages and calls that are not proved yet, each behind a contract
//! that is stated under `pending_holds` and not proved. Its family's proof takes the entries over and
//! deletes this file.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;

#[verus_verify]
impl Lowerer<'_> {
    /// Stated and not proved yet: the other functions that are filters.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(c) ==> true_there(old(self).plans(), old(self).query@, cols.layout(), c.test, says_call(*call, false, old(self).depth as nat))
                && captures_fit(old(self).plans(), old(self).query@, cols.layout(), c.extracts@, call_captures(old(self).query@, *call, old(self).depth as nat)),
    )]
    pub(in crate::cql) fn call_tested_rest(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        self.call_test(call, cols)
    }

    /// Stated and not proved yet: the value of a function, and whether it is a number.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(v) ==> worth_there(old(self).plans(), old(self).query@, cols.layout(), v.0, value_of_call(*call, old(self).depth as nat))
                && holds_field(old(self).plans(), old(self).query@, cols.layout(), value_of_call(*call, old(self).depth as nat), v.1),
    )]
    pub(in crate::cql) fn call_valued(
        &mut self,
        call: &Call,
        cols: &Columns,
    ) -> Option<(Term, bool)> {
        let (term, ty) = self.function_value(call, cols)?;
        Some((term, ty == Ty::Num))
    }
}
