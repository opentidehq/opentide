//! `GROK`, and the commands that are boxes.
//!
//! Verus: pending #5242
//!
//! `DISSECT`, `ENRICH`, `SAMPLE` and a `GROK` that the engine reads are proved in the frame
//! of `staged` against [`stages`](super::stages): see `asked_proof`.

use opentide_core::ByteSpan;
use opentide_esql::reading::{self, Command, Expr, Field, Grok, Other, Pattern, Rename, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::asked_proof::{
    answers_some, covers_parts, filled_columns, gives_part, gives_parts, grok_parts, grok_step,
    grok_told, is_told, lemma_gives_sample, lemma_gives_told, lemma_stage_read, nothing_known,
    other_step, readable, sample_step, sets_columns, stage_read, told_of,
};
#[cfg(verus_keep_ghost)]
use super::call_proof::gives_term;
#[cfg(verus_keep_ghost)]
use super::columns_proof::{named_turns, standing, texts_in, tidy};
use super::expr::{Column, Columns, Env, Lower, Stands, uppercase};
#[cfg(verus_keep_ghost)]
use super::expr_proof::lemma_same_state;
#[cfg(verus_keep_ghost)]
use super::fits::{
    cols_of, extends, keeps, lemma_extends_refl, lemma_extends_trans, proved, written_only,
};
#[cfg(verus_keep_ghost)]
use super::grok_proof::{
    gives_column, grok_ready, groks_step, groups_cols, lemma_gives_grok, sets_groups,
};
use super::grok_terms::column;
use super::grokked::{Number, ReadGrok, read_grok};
#[cfg(verus_keep_ghost)]
use super::grokked::{grok_read, groups_say, lemma_groups_apart};
#[cfg(verus_keep_ghost)]
use super::meaning::{source_at, text_literal, upper};
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, turned};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, grok_pattern, is_single, set_names};
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Ty, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
use crate::profile::Lowers;
use crate::words::BoxRows;

#[cfg(verus_keep_ghost)]
verus! {

/// Whether some arguments of a box are the texts that the query has at some places.
pub(super) open spec fn are_texts(text: Text, at: Seq<ByteSpan>, args: Seq<Argument>) -> bool {
    &&& args.len() == at.len()
    &&& forall|i: int|
        0 <= i < args.len() ==> ((#[trigger] args[i]) matches Argument::Of(term) && forall|
            x: means::Term,
        | #[trigger]
            says_term(term.formal(), x) ==> x == means::Term::Const(
                Value::Str(source_at(text, at[i])),
            ))
}

/// Whether a stage asks the engine of a whole command over `input`: by the command's own name,
/// with the text of each of its parts.
pub(super) open spec fn asks_whole(
    text: Text,
    input: Json,
    called: Text,
    at: Seq<ByteSpan>,
    rows: BoxRows,
    r: Json,
) -> bool {
    exists|args: Seq<Argument>| #[trigger]
        are_texts(text, at, args) && forall|p: means::Plan| #[trigger]
            says_plan(r, p) ==> stage_read(p, seq![input], upper(called), args, rows, None)
}

/// What the box of a `GROK` gives: what [`stages`](super::stages) says of a command that the
/// engine answers.
pub(super) open spec fn grok_asked(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    at: ByteSpan,
    command: Grok,
    r: Json,
) -> bool {
    command.sets is Some && readable(grok_parts(command)) ==> {
        let names = texts_in(command.sets->0@);
        &&& cols_of(after.env) == filled_columns(cols_of(before.env), names)
        &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols_of(before.env), series, turned(by, may))]
            before.aggs is None && named_turns(by) && gives(
                input,
                h,
                cols_of(before.env),
                series,
                turned(by, may),
            ) && is_told(
                before,
                input,
                h,
                upper("grok"@),
                grok_parts(command),
                names,
                grok_told(h.t, cols_of(before.env), at, command),
            ) ==> {
                let more = How { t: h.t, named: after.s.named() };
                &&& gives(
                    r,
                    more,
                    cols_of(after.env),
                    series,
                    turned(by, then(may, standing(grok_step(h.t, at, command)))),
                )
                &&& tidy(r, more, cols_of(after.env))
            }
    }
}

/// Whether the lowering reads the pattern of a `GROK` itself, and asks no engine.
pub(super) open spec fn is_read_here(command: Grok) -> bool {
    &&& command.is_value
    &&& text_literal(command.pattern) matches Some(text) && grok_read(text) is Some
}

/// What a `GROK` gives whose pattern is read: what [`stages`](super::stages) says of its groups.
pub(super) open spec fn grok_lowered(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    command: Grok,
    r: Json,
) -> bool {
    grok_pattern(command) is Some && proved(command.of) && !written_only(command.of) ==> {
        &&& cols_of(after.env) == groups_cols(
            cols_of(before.env),
            grok_pattern(command)->0.groups,
            is_single(cols_of(before.env), command.of),
        )
        &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols_of(before.env), series, turned(by, may))]
            before.aggs is None && named_turns(by) && grok_ready(before, input, h, command)
                && gives(input, h, cols_of(before.env), series, turned(by, may)) ==> {
                let more = How { t: h.t, named: after.s.named() };
                &&& gives(
                    r,
                    more,
                    cols_of(after.env),
                    series,
                    turned(by, then(may, standing(groks_step(h.t, command)))),
                )
                &&& tidy(r, more, cols_of(after.env))
            }
    }
}

} // verus!

/// Where a query writes each of some patterns.
#[verus_spec(r =>
    ensures
        r@ == of@.map_values(|one: Pattern| one.at),
)]
pub(super) fn places_of_patterns(of: &[Pattern]) -> Vec<ByteSpan> {
    let mut r = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            r@ =~= of@.take(i as int).map_values(|one: Pattern| one.at),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        r.push(of[i].at);
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    r
}

/// Where a query writes each of some clauses of a `RENAME`.
#[verus_spec(r =>
    ensures
        r@ == of@.map_values(|one: Rename| one.at),
)]
pub(super) fn places_of_clauses(of: &[Rename]) -> Vec<ByteSpan> {
    let mut r = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            r@ =~= of@.take(i as int).map_values(|one: Rename| one.at),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        r.push(of[i].at);
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    r
}

/// Where a query writes each of some fields, and then each of some others.
#[verus_spec(r =>
    ensures
        r@ == of@.map_values(|one: Field| one.at) + more@.map_values(|one: Field| one.at),
)]
pub(super) fn places_of_fields(of: &[Field], more: &[Field]) -> Vec<ByteSpan> {
    let mut r = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            r@ =~= of@.take(i as int).map_values(|one: Field| one.at),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        r.push(of[i].at);
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= more@.len(),
            r@ =~= of@.map_values(|one: Field| one.at) + more@.take(k as int).map_values(|one: Field| one.at),
        decreases more@.len() - k,
    ))]
    while k < more.len() {
        r.push(more[k].at);
        k += 1;
    }
    proof! { assert(more@.take(k as int) =~= more@); }
    r
}

/// Where a part of a command stands: it chooses no row.
#[verus_verify]
const NOWHERE: Stands = Stands {
    choosing: false,
    several: false,
    under_not: false,
};

/// The columns that `IP_LOCATION`, without options, sets under its target.
const PLACE: &[&str] = &[
    "country_iso_code",
    "country_name",
    "continent_name",
    "region_iso_code",
    "region_name",
    "city_name",
    "location",
];

/// The columns that `URI_PARTS` sets under its target.
const URI: &[&str] = &[
    "domain",
    "fragment",
    "path",
    "extension",
    "port",
    "query",
    "scheme",
    "user_info",
    "username",
    "password",
];

/// The columns that `REGISTERED_DOMAIN` sets under its target.
const DOMAIN: &[&str] = &[
    "domain",
    "registered_domain",
    "top_level_domain",
    "subdomain",
];

/// The columns that `USER_AGENT`, without options, sets under its target.
const AGENT: &[&str] = &[
    "name",
    "version",
    "os.name",
    "os.version",
    "os.full",
    "device.name",
];

#[verus_verify]
impl Lower<'_> {
    /// `GROK` with one pattern that no module can write: the engine is asked, row by row.
    ///
    /// It gives what [`stages`](super::stages) says of the command where the engine answers
    /// the box as it answers the command (`asked_proof::answers_rows`).
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs is None <==> old(self).aggs is None,
            old(self).aggs is None ==> final(self).carried == old(self).carried && final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series,
            extends(*old(self), *final(self)),
            grok_asked(*old(self), *final(self), plan.formal(), at, *command, r.formal()),
    )]
    fn grok_boxed(&mut self, plan: Plan, at: ByteSpan, command: &Grok) -> Plan {
        proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
            let ghost cols = cols_of(self.env);
            let ghost parts = grok_parts(*command);
        }
        let first = if command.is_value {
            let value = self.value(&command.of, NOWHERE);
            proof! {
                if readable(parts) {
                    assert(parts[0] is Value);
                    assert(gives_term(before, value.term, command.of, NOWHERE));
                }
            }
            value.term
        } else {
            Term::text(&self.of(command.of.outer))
        };
        proof_decl! { let ghost mid = *self; }
        let pattern = self.value(&command.pattern, NOWHERE);
        proof! {
            if readable(parts) {
                assert(parts[1] is Value);
                lemma_same_state(before, mid, pattern, command.pattern, NOWHERE);
                assert(gives_term(before, pattern.term, command.pattern, NOWHERE));
            }
        }
        let args = vec![Argument::Of(first), Argument::Of(pattern.term)];
        proof_decl! { let ghost asks = args@; }
        let sets = command.sets.clone();
        proof_decl! { let ghost set = sets; }
        let inputs = vec![plan];
        proof! { assert(inputs@.map_values(|x: Plan| x.formal()) =~= seq![input]); }
        let r = self.boxed_stage(at, "grok", args, BoxRows::Each, inputs, sets);
        proof! {
            let more = |h: How| How { t: h.t, named: self.s.named() };
            if command.sets is Some && readable(parts) {
                let names = texts_in(command.sets->0@);
                assert(texts_in(set->0@) =~= names);
                assert(set_names(command.sets)->0 =~= names);
                assert(gives_parts(before, asks, parts));
                assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(input, h, cols, series, turned(by, may))]
                    before.aggs is None && named_turns(by)
                        && gives(input, h, cols, series, turned(by, may))
                        && is_told(
                            before, input, h, upper("grok"@), parts, names,
                            grok_told(h.t, cols, at, *command),
                        ) implies gives(
                        r.formal(), more(h), cols_of(self.env), series,
                        turned(by, then(may, standing(grok_step(h.t, at, *command)))),
                    ) && tidy(r.formal(), more(h), cols_of(self.env)) by {
                    lemma_gives_told(
                        before, input, r.formal(), upper("grok"@), asks, parts, names,
                        grok_told(h.t, cols, at, *command), grok_step(h.t, at, *command), h, more(h),
                        series, by, may,
                    );
                }
            }
        }
        r
    }

    /// Whether an expression is the name of a column that is known to hold no list.
    #[verus_spec(r =>
        ensures
            r == is_single(cols_of(self.env), *of),
    )]
    fn is_lone(&self, of: &Expr) -> bool {
        let Says::Name(Some(name)) = &of.says else {
            return false;
        };
        match self.env.columns.get(name) {
            Some(column) => column.one,
            None => self.env.clock && name.as_str() == "@timestamp",
        }
    }

    /// `GROK` with one pattern. One that is read here sets a column for each of its groups, by
    /// a regular expression; of another the engine is asked.
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs is None <==> old(self).aggs is None,
            old(self).aggs is None ==> final(self).carried == old(self).carried && final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series,
            extends(*old(self), *final(self)),
            !is_read_here(*command) ==> grok_asked(*old(self), *final(self), plan.formal(), at, *command, r.formal()),
            is_read_here(*command) ==> grok_lowered(*old(self), *final(self), plan.formal(), *command, r.formal()),
    )]
    pub(super) fn grok(&mut self, plan: Plan, at: ByteSpan, command: &Grok) -> Plan {
        let pattern = if command.is_value {
            self.string(&command.pattern)
        } else {
            None
        };
        let read = match &pattern {
            Some(pattern) => read_grok(pattern),
            None => None,
        };
        match read {
            Some(read) => self.grok_read(plan, command, &read),
            None => self.grok_boxed(plan, at, command),
        }
    }

    /// The same, of a pattern that is read.
    #[verus_spec(r =>
        requires
            text_literal(command.pattern) matches Some(text) && grok_read(text) matches Some(s)
                && s.pattern == read.pattern@ && s.groups == groups_say(read.groups@),
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs is None <==> old(self).aggs is None,
            old(self).aggs is None ==> final(self).carried == old(self).carried && final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series,
            extends(*old(self), *final(self)),
            grok_lowered(*old(self), *final(self), plan.formal(), *command, r.formal()),
    )]
    fn grok_read(&mut self, plan: Plan, command: &Grok, read: &ReadGrok) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
            let ghost cols = cols_of(self.env);
            let ghost groups = groups_say(read.groups@);
            let ghost said = grok_read(text_literal(command.pattern)->0)->0;
        }
        let lone = self.is_lone(&command.of);
        let of = self.value(&command.of, NOWHERE);
        proof_decl! { let ghost mid = *self; }
        proof! {
            lemma_groups_apart(text_literal(command.pattern)->0);
            assert forall|i: int| 0 <= i < read.groups@.len() implies (#[trigger] read.groups@[i]).inner@ != "named"@ by {
                assert(groups[i].inner == read.groups@[i].inner@);
            }
            assert(groups.take(0) =~= Seq::empty());
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= read.groups@.len(),
                groups == groups_say(read.groups@),
                forall|i: int| 0 <= i < read.groups@.len() ==> (#[trigger] read.groups@[i]).inner@ != "named"@,
                set@.len() == k,
                self.text == mid.text,
                self.aggs == mid.aggs,
                self.carried == mid.carried,
                self.last_cut == mid.last_cut,
                self.env.series == mid.env.series,
                self.s == mid.s,
                self.names == mid.names,
                cols_of(self.env) == groups_cols(cols, groups.take(k as int), lone),
                said.pattern == read.pattern@,
                said.groups == groups,
                forall|i: int| 0 <= i < k ==> (#[trigger] set@[i]).0@ == doubled(groups[i].column) && gives_column(set@[i].1, of.term, lone, said, i),
            decreases read.groups@.len() - k,
        ))]
        while k < read.groups.len() {
            proof_decl! { let ghost had = set@; }
            let group = &read.groups[k];
            let ty = match group.to {
                None => Ty::Text,
                Some(Number::Int) => Ty::Int,
                Some(Number::Real) => Ty::Double,
            };
            set.push((stored(&group.column), column(&of.term, lone, read, k)));
            let made = Column::made(&group.column, ty, lone);
            self.env.columns.insert(group.column.clone(), made);
            proof! {
                assert(groups.take(k + 1).drop_last() =~= groups.take(k as int));
                assert(groups.take(k + 1).last() == read.groups@[k as int].says());
                assert(gives_column(set@[k as int].1, of.term, lone, said, k as int));
                assert forall|i: int| 0 <= i < k + 1 implies (#[trigger] set@[i]).0@ == doubled(groups[i].column)
                    && gives_column(set@[i].1, of.term, lone, said, i) by {
                    if i < k {
                        assert(set@[i] == had[i]);
                    }
                }
            }
            k += 1;
        }
        proof_decl! { let ghost sets = set@; }
        let r = plan.map(set);
        proof! {
            assert(groups.take(k as int) =~= groups);
            if grok_pattern(*command) is Some && proved(command.of) && !written_only(command.of) {
                let after = *self;
                assert(sets_groups(sets, of.term, lone, grok_pattern(*command)->0));
                assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(input, h, cols, series, turned(by, may))]
                    before.aggs is None && named_turns(by) && grok_ready(before, input, h, *command)
                        && gives(input, h, cols, series, turned(by, may)) implies ({
                        let more = How { t: h.t, named: after.s.named() };
                        &&& gives(
                            r.formal(), more, cols_of(after.env), series,
                            turned(by, then(may, standing(groks_step(h.t, *command)))),
                        )
                        &&& tidy(r.formal(), more, cols_of(after.env))
                    }) by {
                    lemma_gives_grok(
                        before, input, r.formal(), sets, of, *command, lone, h,
                        How { t: h.t, named: after.s.named() }, series, by, may,
                    );
                }
            }
            assert(grok_lowered(before, *self, input, *command, r.formal()));
        }
        r
    }

    /// The columns that a command sets which `stages` says otherwise.
    // unproved(pending #5242): `IP_LOCATION`, `URI_PARTS`, `REGISTERED_DOMAIN` and
    // `USER_AGENT` set columns under their target that `stages` leaves to the engine, and
    // `COMPLETION` and `CHANGE_POINT` one of a type that it says (`steps::is_sayable`).
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    fn other_sets(of: &Other) -> Option<Vec<String>> {
        let under_target = |columns: &[&str]| {
            let target = of.target.as_ref()?;
            Some(
                columns
                    .iter()
                    .map(|c| format!("{target}.{c}"))
                    .collect::<Vec<_>>(),
            )
        };
        match of.kind {
            Command::IpLocation if !of.has_options => under_target(PLACE),
            Command::UriParts => under_target(URI),
            Command::RegisteredDomain => under_target(DOMAIN),
            Command::UserAgent if !of.has_options => under_target(AGENT),
            Command::Completion => match (of.is_assigned, &of.target) {
                (true, target) => target.clone().map(|t| vec![t]),
                (false, _) => Some(vec!["completion".to_owned()]),
            },
            Command::ChangePoint if !of.has_as => {
                Some(vec!["type".to_owned(), "pvalue".to_owned()])
            }
            _ => None,
        }
    }

    /// Nothing is known of the columns or the order after a command that is not read.
    #[verus_spec(
        ensures
            final(self).text == old(self).text,
            final(self).aggs == old(self).aggs,
            final(self).s == old(self).s,
            final(self).names == old(self).names,
            final(self).carried@.len() == 0,
            cols_of(final(self).env) == nothing_known(),
            final(pipe).most is None,
            final(pipe).turns() =~= Seq::empty(),
    )]
    pub(super) fn forget(&mut self, pipe: &mut Pipe) {
        pipe.most = None;
        pipe.order.clear();
        self.carried.clear();
        self.env = Env {
            columns: Columns(Vec::new()),
            open: true,
            ecs: false,
            clock: false,
            series: false,
        };
    }

    /// The commands that are boxes, with the columns each sets.
    ///
    /// Of `DISSECT` and `ENRICH` whose columns the query names, and of `SAMPLE`, it gives
    /// what [`stages`](super::stages) says where the engine answers the box as it answers
    /// the command (`asked_proof::answers_rows`).
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(self).aggs is None <==> old(self).aggs is None,
            sets_columns(*of) ==> {
                let names = texts_in(of.sets->0@);
                &&& *final(pipe) == *old(pipe)
                &&& old(self).aggs is None ==> final(self).carried == old(self).carried && final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series
                &&& cols_of(final(self).env) == filled_columns(cols_of(old(self).env), names)
                &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))]
                    old(self).aggs is None && named_turns(by)
                        && gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))
                        && is_told(
                            *old(self), plan.formal(), h, upper(of.name@), of.parts@, names,
                            told_of(h.t, cols_of(old(self).env), at, *of),
                        ) ==> {
                        let more = How { t: h.t, named: final(self).s.named() };
                        &&& gives(
                            r.formal(), more, cols_of(final(self).env), series,
                            turned(by, then(may, standing(other_step(h.t, at, *of)))),
                        )
                        &&& tidy(r.formal(), more, cols_of(final(self).env))
                    }
            },
            of.kind is Sample && readable(of.parts@) ==> {
                &&& *final(pipe) == *old(pipe)
                &&& old(self).aggs is None ==> final(self).carried == old(self).carried && final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series
                &&& final(self).env == old(self).env
                &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))]
                    old(self).aggs is None && h.t.text == old(self).text@
                        && h.named == old(self).s.named()
                        && gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))
                        && covers_parts(plan.formal(), h, cols_of(old(self).env), of.parts@)
                        && answers_some(h.t, upper(of.name@)) ==> {
                        let more = How { t: h.t, named: final(self).s.named() };
                        &&& gives(
                            r.formal(), more, cols_of(old(self).env), series,
                            turned(by, then(may, sample_step())),
                        )
                        &&& tidy(plan.formal(), h, cols_of(old(self).env))
                            ==> tidy(r.formal(), more, cols_of(old(self).env))
                    }
            },
    )]
    pub(super) fn other(&mut self, plan: Plan, at: ByteSpan, of: &Other, pipe: &mut Pipe) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
            let ghost cols = cols_of(self.env);
        }
        let sets = match of.kind {
            Command::Enrich | Command::Dissect => of.sets.clone(),
            Command::Sample => Some(Vec::new()),
            _ => Self::other_sets(of),
        };
        proof_decl! { let ghost set = sets; }
        let rows = match of.kind {
            Command::Sample => BoxRows::Some,
            Command::Else => BoxRows::Any,
            _ => BoxRows::Each,
        };
        // These leave the other columns and the order as they are.
        if matches!(of.kind, Command::Else) {
            self.forget(pipe);
        }
        let args = self.given(&of.parts);
        proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
        proof_decl! { let ghost asks = args@; }
        let inputs = vec![plan];
        proof! { assert(inputs@.map_values(|x: Plan| x.formal()) =~= seq![input]); }
        let r = self.boxed_stage(at, &of.name, args, rows, inputs, sets);
        proof! {
            let more = |h: How| How { t: h.t, named: self.s.named() };
            assert(extends(before, *self));
            if sets_columns(*of) {
                let names = texts_in(of.sets->0@);
                assert(texts_in(set->0@) =~= names);
                assert(set_names(of.sets)->0 =~= names);
                assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(input, h, cols, series, turned(by, may))]
                    before.aggs is None && named_turns(by)
                        && gives(input, h, cols, series, turned(by, may))
                        && is_told(
                            before, input, h, upper(of.name@), of.parts@, names,
                            told_of(h.t, cols, at, *of),
                        ) implies gives(
                        r.formal(), more(h), cols_of(self.env), series,
                        turned(by, then(may, standing(other_step(h.t, at, *of)))),
                    ) && tidy(r.formal(), more(h), cols_of(self.env)) by {
                    lemma_gives_told(
                        before, input, r.formal(), upper(of.name@), asks, of.parts@, names,
                        told_of(h.t, cols, at, *of), other_step(h.t, at, *of), h, more(h),
                        series, by, may,
                    );
                }
            }
            if of.kind is Sample && readable(of.parts@) {
                assert(texts_in(set->0@) =~= Seq::<Text>::empty());
                assert(texts_in(set->0@).map_values(|n: Text| doubled(n)) =~= Seq::<Text>::empty());
                assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(input, h, cols, series, turned(by, may))]
                    before.aggs is None && h.t.text == before.text@ && h.named == before.s.named()
                        && gives(input, h, cols, series, turned(by, may))
                        && covers_parts(input, h, cols, of.parts@)
                        && answers_some(h.t, upper(of.name@)) implies gives(
                        r.formal(), more(h), cols, series, turned(by, then(may, sample_step())),
                    ) && (tidy(input, h, cols) ==> tidy(r.formal(), more(h), cols)) by {
                    lemma_gives_sample(
                        before, input, r.formal(), upper(of.name@), asks, of.parts@, h, more(h),
                        series, by, may,
                    );
                }
            }
        }
        r
    }

    /// Commands that are not read, as a box of their text.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> stage_read(
                p,
                inputs@.map_values(|x: Plan| x.formal()),
                upper(source_at(old(self).text@, at)),
                Seq::empty(),
                BoxRows::Any,
                None,
            ),
    )]
    pub(super) fn unread(&mut self, at: ByteSpan, inputs: Vec<Plan>) -> Plan {
        let text = self.of(at);
        let args = Vec::new();
        proof! { assert(args@ =~= Seq::<Argument>::empty()); }
        self.boxed_stage(at, &text, args, BoxRows::Any, inputs, None)
    }

    /// Parts of a command as the arguments of a box.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            readable(parts@) ==> gives_parts(*old(self), r@, parts@),
    )]
    pub(super) fn given(&mut self, parts: &[reading::Given]) -> Vec<Argument> {
        proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
        let mut args = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                args@.len() == i,
                keeps(*old(self), *self),
                readable(parts@) ==> forall|k: int| 0 <= k < i ==> gives_part(
                    *old(self),
                    #[trigger] args@[k],
                    parts@[k],
                ),
        ))]
        while i < parts.len() {
            proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
            proof_decl! { let ghost before = *self; }
            let term = match &parts[i] {
                reading::Given::Value(of) => {
                    let value = self.value(of, NOWHERE);
                    proof! {
                        if readable(parts@) {
                            assert(parts@[i as int] is Value);
                            lemma_same_state(*old(self), before, value, *of, NOWHERE);
                            assert(gives_term(*old(self), value.term, *of, NOWHERE));
                        }
                    }
                    value.term
                }
                reading::Given::Text(at) => Term::text(&self.of(*at)),
            };
            args.push(Argument::Of(term));
            i += 1;
        }
        args
    }

    /// The texts of parts of a command as the arguments of a box.
    #[verus_spec(r =>
        ensures
            are_texts(self.text@, parts@, r@),
    )]
    pub(super) fn texts(&self, parts: &[ByteSpan]) -> Vec<Argument> {
        let mut args = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                are_texts(self.text@, parts@.take(i as int), args@),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            args.push(Argument::Of(Term::text(&self.of(parts[i]))));
            i += 1;
        }
        proof! { assert(parts@.take(i as int) =~= parts@); }
        args
    }

    /// A command that no module can say: the engine is asked of the whole of it, by its own name
    /// and with the text of each of its parts.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            keeps(*old(self), *final(self)),
            asks_whole(old(self).text@, plan.formal(), called@, parts@, rows, r.formal()),
    )]
    pub(super) fn whole_boxed(
        &mut self,
        plan: Plan,
        at: ByteSpan,
        called: &str,
        parts: &[ByteSpan],
        rows: BoxRows,
    ) -> Plan {
        proof_decl! {
            let ghost input = plan.formal();
            let ghost text = self.text@;
        }
        let args = self.texts(parts);
        proof_decl! { let ghost said = args@; }
        let r = self.boxed_stage(at, called, args, rows, vec![plan], None);
        proof! {
            broadcast use lemma_extends_refl;
            assert(seq![plan].map_values(|x: Plan| x.formal()) =~= seq![input]);
            assert(are_texts(text, parts@, said));
        }
        r
    }

    /// A stage as a box, with what its row says of it and the columns it sets.
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs == old(self).aggs,
            final(self).s == old(self).s,
            final(self).names == old(self).names,
            old(self).aggs is None ==> final(self).carried == old(self).carried && final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series,
            sets is None ==> *final(self) == *old(self),
            sets matches Some(names) ==> cols_of(final(self).env)
                == filled_columns(cols_of(old(self).env), texts_in(names@)),
            sets matches Some(names) && names@.len() == 0 ==> final(self).env == old(self).env,
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> stage_read(
                p,
                inputs@.map_values(|x: Plan| x.formal()),
                upper(called@),
                args@,
                rows,
                match sets {
                    Some(names) => Some(texts_in(names@).map_values(|n: Text| doubled(n))),
                    None => None,
                },
            ),
    )]
    pub(super) fn boxed_stage(
        &mut self,
        at: ByteSpan,
        called: &str,
        args: Vec<Argument>,
        rows: BoxRows,
        inputs: Vec<Plan>,
        sets: Option<Vec<String>>,
    ) -> Plan {
        proof_decl! {
            let ghost cols = cols_of(self.env);
            let ghost over = inputs@;
            let ghost before = *self;
        }
        let name = uppercase(called);
        let of = match self.s.profile().row("command", called) {
            Some(row) => match &row.lowers {
                Lowers::Box(says) => says.of(&name, args),
                _ => Boxed::new(&name, Why::Unsupported, args),
            },
            None => Boxed::new(&name, Why::Unsupported, args),
        };
        let place = self.s.place(at);
        proof_decl! { let ghost asks = of; }
        let node = Plan::boxed(of, inputs, rows);
        proof_decl! { let ghost bare = node.formal(); }
        let made = node.at(place, self.s.via());
        proof_decl! { let ghost placed = made.formal(); }
        let Some(sets) = sets else {
            proof! {
                assert forall|p: means::Plan| #[trigger] says_plan(placed, p) implies stage_read(
                    p, over.map_values(|x: Plan| x.formal()), upper(called@), args@, rows, None,
                ) by {
                    lemma_stage_read(asks, over, rows, None, bare, placed, placed, p);
                }
            }
            return made;
        };
        let mut names: Vec<String> = Vec::new();
        let mut i = 0;
        proof! { assert(texts_in(sets@.take(0)) =~= Seq::<Text>::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sets@.len(),
                names@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == doubled(sets@[k]@),
                self.text == before.text,
                self.aggs == before.aggs,
                self.s == before.s,
                before.aggs is None ==> self.carried == before.carried && self.last_cut == before.last_cut && self.env.series == before.env.series,
                i == 0 ==> self.env == before.env,
                cols_of(self.env) == filled_columns(cols, texts_in(sets@.take(i as int))),
            decreases sets@.len() - i,
        ))]
        while i < sets.len() {
            let name = &sets[i];
            let column = Column::made(name, Ty::Unknown, false);
            self.env.columns.insert(name.clone(), column);
            names.push(stored(name));
            proof! {
                let now = texts_in(sets@.take(i as int + 1));
                assert(now.drop_last() =~= texts_in(sets@.take(i as int)));
                assert(now.last() == name@);
                assert(cols_of(self.env) == filled_columns(cols, now));
            }
            i += 1;
        }
        proof! { assert(sets@.take(sets@.len() as int) =~= sets@); }
        proof_decl! { let ghost stored_names = names@; }
        let r = made.sets(names);
        proof! {
            let doubles = texts_in(sets@).map_values(|n: Text| doubled(n));
            assert(texts_in(stored_names) =~= doubles);
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies stage_read(
                p, over.map_values(|x: Plan| x.formal()), upper(called@), args@, rows, Some(doubles),
            ) by {
                lemma_stage_read(
                    asks, over, rows, Some(stored_names), bare, placed, r.formal(), p,
                );
            }
        }
        r
    }
}
