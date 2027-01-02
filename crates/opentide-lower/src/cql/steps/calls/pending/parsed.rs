//! The parsing stages: `parseCsv()`, `kvParse()` and `parseJson()`. Which of them a call is, is proved; what each makes
//! is behind a contract that is stated under `pending_holds` and not proved. Its proof takes the entry over; the file
//! goes with the last.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::parsed::{csv_means, json_means, kv_means};

#[verus_verify]
impl Lowerer<'_> {
    /// `parseCsv()`, `kvParse()` and `parseJson()`: each is lowered, or is its box.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (parse_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn parse_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof! {
            reveal_strlit("parseCsv");
            reveal_strlit("kvParse");
            reveal_strlit("parseJson");
        }
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
        }
        let name = call.name.as_str();
        if name == "parseCsv" {
            if self.csv_entry(call, flow, at) {
                proof! {
                    let s = choose|s: Stage| #[trigger] csv_means(*call, s) && flow.may() == behind(was, s);
                    assert(parse_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            } else {
                self.boxed_call(call, flow, at);
            }
        } else if name == "kvParse" {
            if self.kv_entry(call, flow, at) {
                proof! {
                    let s = choose|s: Stage| #[trigger] kv_means(query, *call, s) && flow.may() == behind(was, s);
                    assert(parse_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            } else {
                self.boxed_call(call, flow, at);
            }
        } else if name == "parseJson" {
            self.json_entry(call, flow, at);
            proof! {
                let s = choose|s: Stage| (json_means(query, *call, s) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                if json_means(query, *call, s) {
                    assert(parse_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
        } else {
            self.boxed_call(call, flow, at);
        }
    }

    /// `parseCsv()`: whether it is lowered; if not, the flow is as it was. With its
    /// arguments written out and columns that can be set, the stage is proved
    /// ([`Lowerer::csv_step`]) but for the term of a column's value.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: Stage|
                    #[trigger] csv_means(*call, s) && final(flow).may() == behind(old(flow).may(), s),
    )]
    fn csv_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        self.csv_step(call, flow, at) || self.csv_other(call, flow, at)
    }

    /// Stated and not proved yet: a `parseCsv()` that the proved way does not take.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: Stage|
                    #[trigger] csv_means(*call, s) && final(flow).may() == behind(old(flow).may(), s),
    )]
    fn csv_other(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        self.parse_csv(call, flow, at)
    }

    /// `kvParse()`: whether it is lowered; if not, the flow is as it was. With the
    /// defaults, left out or written out, `as=` or `prefix=`, `field=` and `override=`
    /// it is proved ([`Lowerer::kv_step`]).
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: Stage|
                    #[trigger] kv_means(old(self).query@, *call, s) && final(flow).may() == behind(old(flow).may(), s),
    )]
    fn kv_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        self.kv_step(call, flow, at) || self.kv_other(call, flow, at)
    }

    /// Stated and not proved yet: `kvParse()` without its defaults, or where the proved
    /// way does not take it.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: Stage|
                    #[trigger] kv_means(old(self).query@, *call, s) && final(flow).may() == behind(old(flow).may(), s),
    )]
    fn kv_other(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        self.kv_parse(call, flow, at)
    }

    /// `parseJson()`: it is lowered, or is its box. Where no later stage reads a column under
    /// the prefix it is proved ([`Lowerer::json_step`]), and with `handleNull=discard` where
    /// they are all names of members ([`Lowerer::json_read`]).
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (json_means(old(self).query@, *call, s) || is_box(s)) && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn json_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.json_step(call, flow, at) && !self.json_read(call, flow, at) {
            self.json_other(call, flow, at);
        }
    }

    /// Stated and not proved yet: `parseJson()` where neither [`Lowerer::json_step`] nor
    /// [`Lowerer::json_read`] takes it.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (json_means(old(self).query@, *call, s) || is_box(s)) && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn json_other(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.parse_json(call, flow, at);
    }
}
