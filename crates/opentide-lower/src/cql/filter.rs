//! Filters: field filters, free text, regular expressions and the connectives.
//!
//! What is proved: a filter, with its fields against values, its free searches and
//! its connectives, holds exactly where `meaning`'s `holds` says so, wherever the
//! row is seen. What a named group takes is not claimed, and what puts a filter
//! into a plan (`filter_step`, `extract`) is not proved.

use opentide_core::ByteSpan;
use opentide_cql::reading::{self, Asks, Compared, Operand, Sign};
use opentide_mir::spelled::{characters, writes_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_pred;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{contains, fold, glob as matched, is_number, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Text, Value, column, leaves, lemma_one_is_settled, listed, one, own,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, From, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, dressed, each_says, lemma_dressed, lemma_marked, op_says, put_in, says,
    says_term,
};
#[cfg(verus_keep_ghost)]
use crate::placed::{each_when, lemma_each_when};
use crate::placed::{literal, put, term};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells, made_so};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_any_value;
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_leaves_are_flat;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_all_tells, lemma_any_tells, lemma_literal_tells, lemma_row_gives, tells,
    there, true_when, worth,
};
use crate::words::{As, Case, Truth, Wildcards};

#[cfg(verus_keep_ghost)]
use super::compared::{
    as_texts, lemma_any_passes, lemma_one_passes, lemma_text_compare, lemma_written, meant, text_is,
};
pub(super) use super::compared::{number, text_test};
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, compared, counted, equals, field, found, free, holds, needed_number, open_name, ordered,
    other, parameter_text, read, sent, some_found, some_matches, text_filter, text_matches, unsaid,
    written_number,
};
#[cfg(verus_keep_ghost)]
use super::patterns::found_in;
pub(super) use super::patterns::{Regexp, literal_regexp, regexp};
#[cfg(verus_keep_ghost)]
use super::seen::{Place, lemma_field_seen, lemma_seen, one_string, vendors};
use super::text::{self, Pattern};
use super::{Columns, DEPTH, Event, Flow, KEPT, Lowerer};

/// The column that holds the event as it was sent.
#[verus_verify]
pub(super) const RAW: &str = "@rawstring";

/// A filter as a predicate, with the columns its named groups add.
#[verus_verify]
pub(super) struct Cond {
    pub test: Predicate,
    pub extracts: Vec<(String, Term)>,
}

#[verus_verify]
impl Cond {
    #[verus_spec(r => ensures r.test == test, r.extracts@.len() == 0)]
    pub(super) fn of(test: Predicate) -> Self {
        Self {
            test,
            extracts: Vec::new(),
        }
    }
}

impl Lowerer<'_> {
    /// A stage that is a filter.
    // unproved(pending #5245): it adds a node to the plan.
    pub(super) fn filter_step(&mut self, filter: &reading::Filter, flow: &mut Flow) {
        let at = filter.at;
        let cond = self.condition(filter, &flow.cols);
        self.node(flow, at, |plan| plan.filter(cond.test));
        self.extract(flow, cond.extracts, at);
    }

    /// The columns of named groups, added to each row.
    // unproved(pending #5245): a stage's matter, as the columns it sets.
    pub(super) fn extract(&mut self, flow: &mut Flow, extracts: Vec<(String, Term)>, at: ByteSpan) {
        if extracts.is_empty() {
            return;
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        for (name, term) in extracts {
            match set.iter_mut().find(|(n, _)| *n == name) {
                Some((_, first)) => {
                    *first = self.at(Term::call("coalesce", vec![first.again(), term]), at);
                }
                None => set.push((name, term)),
            }
        }
        for (name, term) in &mut set {
            let old = self.at(Term::field(name, None), at);
            *term = self.at(Term::call("coalesce", vec![term.again(), old]), at);
            flow.cols.set(name, false);
        }
        self.node(flow, at, |plan| plan.map(set));
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// What a named group of an expression takes from a value.
    #[verus_spec()]
    pub(super) fn capture(&self, of: Term, re: &Regexp, group: u32) -> Term {
        let term = Term::call("capture", vec![of])
            .with("pattern", re.pattern.as_str())
            .with("dialect", "java")
            .with("group", group)
            .with("case", self.case(re.insensitive, "regex_case"));
        if re.flags.is_empty() {
            term
        } else {
            term.with("flags", re.flags)
        }
    }

    /// The columns an expression adds, from a value written anew for each.
    // unproved(pending #5245): what the columns of named groups hold.
    #[verus_spec()]
    pub(super) fn captures(&self, of: &Term, re: &Regexp, at: ByteSpan) -> Vec<(String, Term)> {
        let mut r = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= re.groups@.len(),
            decreases re.groups@.len() - i
        ))]
        while i < re.groups.len() {
            let from = term(&self.s, of.again(), at);
            let captured = self.capture(from, re, re.groups[i].1);
            r.push((re.groups[i].0.clone(), term(&self.s, captured, at)));
            i += 1;
        }
        r
    }

    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r.test, s, compared(q, *filter, at)),
    )]
    fn field_filter(&self, filter: &Compared, cols: &Columns, at: ByteSpan) -> Cond {
        let Some(name) = &filter.field else {
            return Cond::of(self.boxed_test(at, "filter", Why::Dynamic, cols));
        };
        let name_at = filter.field_at;
        let value_at = filter.value_at;
        let sign = filter.sign;
        match &filter.value {
            Operand::Regex(of) => self.expression_filter(name, of, sign, cols, (at, name_at)),
            Operand::Parameter(of) => Cond::of(self.parameter_filter(name, sign, of, cols, at)),
            Operand::Text(value) => {
                Cond::of(self.compare(name, sign, value, cols, (at, name_at, value_at)))
            }
        }
    }

    /// `field = /regex/`, or `!=`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r.test, s, meaning::regex_filter(q, name@, sign, *of, at)),
    )]
    fn expression_filter(
        &self,
        name: &str,
        of: &reading::Regex,
        sign: Sign,
        cols: &Columns,
        (at, name_at): (ByteSpan, ByteSpan),
    ) -> Cond {
        let regex = literal_regexp(of);
        let (Some(re), Sign::Eq | Sign::Ne) = (regex, sign) else {
            return Cond::of(self.boxed_test(at, "regex", Why::Unsupported, cols));
        };
        let negated = matches!(sign, Sign::Ne);
        let read = self.read(name, cols, name_at).0;
        proof_decl! { let ghost tested_term = read; }
        let test = self.regex_test(read, &re, negated);
        proof_decl! { let ghost made = test; }
        let extracts = if negated {
            Vec::new()
        } else {
            self.captures(&self.read(name, cols, name_at).0, &re, at)
        };
        let test = test.written(word(sign));
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, test, s, meaning::regex_filter(q, name@, sign, *of, at)) by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_field_seen(self.place(*cols), q, w, s, name@);
                let v = field(q, name@);
                assert(worth(w, tested_term, s, v));
                assert(true_when(w, made, s, found(q, v, of.pattern@, of.flags@) != negated));
                lemma_as_dressed(w, test, made, s, meaning::regex_filter(q, name@, sign, *of, at));
            }
        }
        Cond { test, extracts }
    }

    /// `field op value`, the value being written.
    #[verus_spec(r =>
        ensures
            get(r.formal(), "from"@) is None,
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, text_filter(q, name@, sign, value@)),
    )]
    pub(super) fn compare(
        &self,
        name: &str,
        sign: Sign,
        value: &str,
        cols: &Columns,
        (at, name_at, value_at): (ByteSpan, ByteSpan, ByteSpan),
    ) -> Predicate {
        let negated = matches!(sign, Sign::Ne);
        let (read, numeric) = self.read(name, cols, name_at);
        proof_decl! { let ghost tested_term = read; }
        let test = match sign {
            Sign::Eq | Sign::Ne => self.equality(read, numeric, value, negated, (at, value_at)),
            Sign::Like => self.like(read, value, value_at),
            Sign::Lt | Sign::Le | Sign::Gt | Sign::Ge => {
                self.order_written(read, sign, value, value_at)
            }
        };
        proof_decl! { let ghost made = test; }
        let r = test.written(word(sign));
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, r, s, text_filter(q, name@, sign, value@)) by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_field_seen(self.place(*cols), q, w, s, name@);
                let v = field(q, name@);
                assert(worth(w, tested_term, s, v));
                assert(numeric == meaning::is_number(q, name@));
                lemma_as_dressed(w, r, made, s, text_filter(q, name@, sign, value@));
            }
        }
        r
    }

    /// `field = value`, or `!=`, by what the pattern asks.
    #[verus_spec(r =>
        ensures
            get(r.formal(), "from"@) is None,
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, read, s, v)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) ==> true_when(w, r, s, equals(q, v, value@, numeric) != negated),
    )]
    fn equality(
        &self,
        read: Term,
        numeric: bool,
        value: &str,
        negated: bool,
        (at, value_at): (ByteSpan, ByteSpan),
    ) -> Predicate {
        match text::pattern(value) {
            Pattern::Any => self.there_or_not(read, negated, at),
            Pattern::Exact(exact) => {
                proof! {
                    if exact@.len() > 0 {
                        assert(exact@[0] != '*');
                    }
                }
                self.exact(read, numeric, &exact, negated, value_at)
            }
            _ => self.starred(read, value, negated, at, value_at),
        }
    }

    /// `field op ?name`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, match sign {
                    Sign::Eq | Sign::Ne | Sign::Like => text_filter(q, name@, sign, parameter_text(q, *parameter)),
                    _ => ordered(sign, field(q, name@), needed_number(q, *parameter)) == Value::Bool(true),
                }),
    )]
    fn parameter_filter(
        &self,
        name: &str,
        sign: Sign,
        parameter: &reading::Parameter,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        match sign {
            Sign::Eq | Sign::Ne | Sign::Like => {
                self.parameter_text_filter(name, sign, parameter, cols, at)
            }
            Sign::Lt | Sign::Le | Sign::Gt | Sign::Ge => {
                self.parameter_order(name, sign, parameter, cols, at)
            }
        }
    }

    /// The same, where the parameter stands for a text: without a value it is `*`.
    #[verus_spec(r =>
        requires
            sign is Eq || sign is Ne || sign is Like,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, text_filter(q, name@, sign, parameter_text(q, *parameter))),
    )]
    fn parameter_text_filter(
        &self,
        name: &str,
        sign: Sign,
        parameter: &reading::Parameter,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        let any = self.anything(name, sign, cols, at);
        match &parameter.default {
            Some(default) if !is_star(default.as_str()) => {
                let stated = self.compare(name, sign, default.as_str(), cols, (at, at, at));
                proof_decl! { let ghost compared_as = stated; }
                let stated = stated.from(From::Default);
                proof_decl! { let ghost defaulted = stated; }
                let stated = put(&self.s, stated, at);
                proof_decl! { let ghost (first, second) = (stated, any); }
                let r = self.either_test("parameter_default", stated, any, cols, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies true_when(w, r, s, text_filter(q, name@, sign, parameter_text(q, *parameter))) by {
                        lemma_star_filter(self.place(*cols), q, w, s, name@, sign);
                        reveal_strlit("*");
                        if other(q, "parameter_default"@) {
                            assert(true_when(w, second, s, text_filter(q, name@, sign, "*"@)));
                        } else {
                            assert(true_when(w, compared_as, s, text_filter(q, name@, sign, default@)));
                            lemma_as_marked(w, defaulted, compared_as, s, text_filter(q, name@, sign, default@));
                            lemma_as_written(w, first, defaulted, s, text_filter(q, name@, sign, default@));
                            assert(true_when(w, first, s, text_filter(q, name@, sign, default@)));
                        }
                    }
                }
                r
            }
            _ => {
                proof! {
                    assert forall|q: Asked| #[trigger] parameter_text(q, *parameter) == "*"@ by {
                        reveal_strlit("*");
                    }
                }
                any
            }
        }
    }

    /// `field = *`, as a parameter without a value asks it.
    #[verus_spec(r =>
        requires
            sign is Eq || sign is Ne || sign is Like,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, text_filter(q, name@, sign, "*"@)),
    )]
    fn anything(&self, name: &str, sign: Sign, cols: &Columns, at: ByteSpan) -> Predicate {
        // Without a value the parameter is `*`.
        let negated = matches!(sign, Sign::Ne);
        let read = self.read(name, cols, at).0;
        proof_decl! { let ghost tested_term = read; }
        let r = self.star_test(read, negated, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, r, s, text_filter(q, name@, sign, "*"@)) by {
                lemma_field_seen(self.place(*cols), q, w, s, name@);
                lemma_star_filter(self.place(*cols), q, w, s, name@, sign);
                let v = field(q, name@);
                assert(worth(w, tested_term, s, v));
            }
        }
        r
    }

    /// The glob `*`: whether there is a value, as a default.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) && one_string(v) ==> true_when(w, r, s, there(v) != negated),
    )]
    fn star_test(&self, read: Term, negated: bool, at: ByteSpan) -> Predicate {
        let made = Term::text("*");
        proof_decl! { let ghost first = made; }
        let star = term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, given) = (read, star); }
        let op = Op::Glob(Choice::of(Case::Exact), Wildcards::Star);
        let how = How {
            all: false,
            every: None,
            converted: Some(As::Str),
            negated,
            missing: if negated { Truth::True } else { Truth::False },
        };
        let values = vec![star];
        proof_decl! { let ghost all = values@; }
        let test = tested(read, op, values, how);
        proof_decl! { let ghost test_made = test; }
        let test = test.from(From::Default);
        proof_decl! { let ghost defaulted = test; }
        let r = put(&self.s, test, at);
        proof! {
            assert(all =~= seq![given]);
            Case::Exact.lemma_reads();
            Wildcards::Star.lemma_reads();
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v)]
                worth(w, tested_term, s, v) && one_string(v) implies true_when(w, r, s, there(v) != negated) by {
                crate::told::lemma_text_worth(w, first, s, "*"@);
                assert(worth(w, given, s, Value::Str("*"@)));
                assert forall|p: means::Predicate| #[trigger] says(test_made.formal(), p) implies tells(w, p, s, there(v) != negated) by {
                    lemma_star_tells(w, p, tested_term, op, all, how, s, v);
                }
                lemma_as_marked(w, defaulted, test_made, s, there(v) != negated);
                lemma_as_written(w, r, defaulted, s, there(v) != negated);
            }
        }
        r
    }

    /// The same, where a number is needed: a default that writes one, or an open
    /// number, which is all there is without it.
    #[verus_spec(r =>
        requires
            sign is Lt || sign is Le || sign is Gt || sign is Ge,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, ordered(sign, field(q, name@), needed_number(q, *parameter)) == Value::Bool(true)),
    )]
    fn parameter_order(
        &self,
        name: &str,
        sign: Sign,
        parameter: &reading::Parameter,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        let read = self.read(name, cols, at).0;
        let bound = self.needed_bound(parameter, cols, at);
        proof_decl! { let ghost (tested_term, given) = (read, bound); }
        let test = self.order(read, sign, bound);
        proof_decl! { let ghost made = test; }
        let r = test.written(word(sign));
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, r, s, ordered(sign, field(q, name@), needed_number(q, *parameter)) == Value::Bool(true)) by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_field_seen(self.place(*cols), q, w, s, name@);
                let v = field(q, name@);
                assert(worth(w, tested_term, s, v));
                let u = choose|u: Value| #[trigger] worth(w, given, s, u) && one_string(u)
                    && counted(u) == counted(needed_number(q, *parameter));
                assert(ordered(sign, v, u) == ordered(sign, v, needed_number(q, *parameter)));
                lemma_as_dressed(w, r, made, s, ordered(sign, v, needed_number(q, *parameter)) == Value::Bool(true));
            }
        }
        r
    }

    /// The number that an order against a parameter takes.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                exists|u: Value| #[trigger] worth(w, r, s, u) && one_string(u)
                    && counted(u) == counted(needed_number(q, *parameter)),
    )]
    fn needed_bound(&self, parameter: &reading::Parameter, cols: &Columns, at: ByteSpan) -> Term {
        let made = Term::any(&self.unknown("parameter_value"));
        proof_decl! { let ghost asked = made; }
        let open = term(&self.s, made, at);
        proof_decl! { let ghost left = open; }
        match &parameter.default {
            Some(default) if writes_number(characters(default.as_str()).as_slice()) => {
                let made = number(default.as_str());
                proof_decl! { let ghost first = made; }
                let stated = term(&self.s, made, at);
                proof_decl! { let ghost second = stated; }
                let r = self.either_term("parameter_default", stated, open, cols, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies exists|u: Value| #[trigger] worth(w, r, s, u) && one_string(u)
                            && counted(u) == counted(needed_number(q, *parameter)) by {
                        lemma_seen(self.place(*cols), q, w, s);
                        lemma_open_number(w, asked, left, s, open_name("parameter_value"@));
                        lemma_written(default@);
                        reveal_strlit("*");
                        let x = (w.env.opened)(open_name("parameter_value"@)).value;
                        if other(q, "parameter_default"@) {
                            assert(!is_number("*"@));
                            assert(worth(w, r, s, x));
                        } else {
                            let u = written_number(default@);
                            assert(worth(w, first, s, u));
                            assert(worth(w, second, s, u));
                            assert(worth(w, r, s, u));
                        }
                    }
                }
                r
            }
            _ => {
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies exists|u: Value| #[trigger] worth(w, open, s, u) && one_string(u)
                            && counted(u) == counted(needed_number(q, *parameter)) by {
                        lemma_seen(self.place(*cols), q, w, s);
                        lemma_open_number(w, asked, open, s, open_name("parameter_value"@));
                        reveal_strlit("*");
                        assert(!is_number("*"@));
                        assert(worth(w, open, s, (w.env.opened)(open_name("parameter_value"@)).value));
                    }
                }
                open
            }
        }
    }

    /// The values of the event a row was made from, where they are still there.
    #[verus_spec(r =>
        ensures
            r is None <==> cols.layout().event is Lost,
            r matches Some(of) ==> forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, of, s, event_value(q)),
    )]
    pub(super) fn event(&self, cols: &Columns, at: ByteSpan) -> Option<Term> {
        proof! { super::lemma_event_kept(*cols); }
        match cols.event {
            Event::Row => {
                self.all_read(cols);
                let made = Term::row();
                proof_decl! { let ghost asked = made; }
                let of = term(&self.s, made, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies worth(w, of, s, event_value(q)) by {
                        lemma_seen(self.place(*cols), q, w, s);
                        lemma_row_value(w, asked, of, q, s);
                    }
                }
                Some(of)
            }
            Event::Kept => {
                let of = self.column_of_row(KEPT, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies worth(w, of, s, event_value(q)) by {
                        lemma_seen(self.place(*cols), q, w, s);
                        reveal_strlit("$event");
                        assert(KEPT@ =~= "$event"@);
                        assert(worth(w, of, s, read(q, KEPT@)));
                    }
                }
                Some(of)
            }
            Event::Lost => None,
        }
    }

    /// A text searched for in the event.
    #[verus_spec(r =>
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, row, s, v)]
                worth(w, row, s, v) ==> true_when(w, r, s, meaning::all_stars(value@)
                    || some_matches(listed(one(v)), meaning::anywhere(value@), Case::Exact)),
    )]
    pub(super) fn contains_row(&self, row: Term, value: &str, at: ByteSpan) -> Predicate {
        let letters = characters(value);
        let (from, to) = trimmed(letters.as_slice());
        if from == to {
            let made = Predicate::literal(Truth::True);
            proof! {
                assert(meaning::all_stars(value@));
                reveal_strlit("from");
                reveal_strlit("lit");
                assert("from"@.len() == 4 && "lit"@.len() == 3);
                reveal_with_fuel(member, 2);
                assert(get(made.formal(), "from"@) is None);
                assert forall|w: World, s: Scope| #[trigger] true_when(w, made, s, true) by {
                    assert forall|p: means::Predicate| #[trigger] says(made.formal(), p) implies tells(w, p, s, true) by {
                        lemma_literal_tells(w, Truth::True, s);
                    }
                }
            }
            return made;
        }
        let mut core = String::new();
        let mut starry = false;
        let mut i = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= i <= to <= letters@.len(),
                core@ == letters@.subrange(from as int, i as int),
                !starry ==> forall|k: int| 0 <= k < core@.len() ==> #[trigger] core@[k] != '*',
                starry ==> exists|k: int| 0 <= k < core@.len() && #[trigger] core@[k] == '*',
            decreases to - i
        ))]
        while i < to {
            proof_decl! { let ghost was = core@; }
            core.push(letters[i]);
            if letters[i] == '*' {
                starry = true;
            }
            proof! {
                assert(core@ =~= letters@.subrange(from as int, i + 1));
                assert(core@[was.len() as int] == letters@[i as int]);
                assert forall|k: int| 0 <= k < was.len() implies core@[k] == #[trigger] was[k] by {}
            }
            i += 1;
        }
        proof! {
            lemma_trimmed(value@, from as int, to as int);
            Case::Exact.lemma_reads();
            Wildcards::Star.lemma_reads();
        }
        if starry {
            let mut around = "*".to_owned();
            around.push_str(core.as_str());
            around.push('*');
            proof! {
                reveal_strlit("*");
                assert(around@ =~= text::stars(1) + core@ + text::stars(1));
            }
            let glob = text::glob(around.as_str());
            let op = Op::Glob(Choice::of(Case::Exact), Wildcards::Star);
            let r = self.search(row, op, glob.as_str(), at);
            proof! {
                text::lemma_runs_ask_one((from + 1) as nat, core@, (letters@.len() - to + 1) as nat);
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, row, s, v)]
                    worth(w, row, s, v) implies true_when(w, r, s, meaning::all_stars(value@)
                        || some_matches(listed(one(v)), meaning::anywhere(value@), Case::Exact)) by {
                    lemma_searched(listed(one(v)), means::Op::Glob(means::Choice::Set(Wildcards::Star)), glob@, meaning::anywhere(value@));
                }
            }
            r
        } else {
            let op = Op::Contains(Choice::of(Case::Exact));
            let r = self.search(row, op, core.as_str(), at);
            proof! {
                text::lemma_asks_part((from + 1) as nat, core@, (letters@.len() - to + 1) as nat);
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, row, s, v)]
                    worth(w, row, s, v) implies true_when(w, r, s, meaning::all_stars(value@)
                        || some_matches(listed(one(v)), meaning::anywhere(value@), Case::Exact)) by {
                    lemma_searched(listed(one(v)), means::Op::Contains, core@, meaning::anywhere(value@));
                }
            }
            r
        }
    }

    /// A test of the values of the event by a written text.
    #[verus_spec(r =>
        requires
            match op {
                Op::Contains(c) => c.formal() == Case::Exact.formal(),
                Op::Glob(c, wildcards) => c.formal() == Case::Exact.formal() && wildcards is Star,
                _ => false,
            },
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, row, s, v)]
                worth(w, row, s, v) ==> true_when(w, r, s, some_so(listed(one(v)), meant_search(op), written@)),
    )]
    fn search(&self, row: Term, op: Op, written: &str, at: ByteSpan) -> Predicate {
        let made = Term::text(written);
        proof_decl! { let ghost first = made; }
        let value = term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, given) = (row, value); }
        let values = vec![value];
        proof_decl! { let ghost all = values@; }
        let r = text_test(row, op, values, Truth::False);
        proof! {
            assert(all =~= seq![given]);
            Case::Exact.lemma_reads();
            Wildcards::Star.lemma_reads();
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v)]
                worth(w, tested_term, s, v) implies true_when(w, r, s, some_so(listed(one(v)), meant_search(op), written@)) by {
                crate::told::lemma_text_worth(w, first, s, written@);
                let u = Value::Str(written@);
                assert(worth(w, given, s, u));
                let holds = some_so(listed(one(v)), meant_search(op), written@);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, holds) by {
                    lemma_search_tells(w, p, tested_term, op, all, s, v, written@);
                }
            }
        }
        r
    }

    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r.test, s, free(q, *value, at)),
    )]
    fn free_text(&self, value: &Operand, cols: &Columns, at: ByteSpan) -> Cond {
        match value {
            Operand::Regex(of) => self.free_regex(of, cols, at),
            Operand::Parameter(of) => Cond::of(self.free_parameter(of, cols, at)),
            Operand::Text(written) => Cond::of(self.free_written(written, cols, at)),
        }
    }

    /// A text that the query writes, searched for in the event.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, meaning::free_text(q, written@, Case::Exact, at)),
    )]
    fn free_written(&self, written: &str, cols: &Columns, at: ByteSpan) -> Predicate {
        // A search for anything is met by every row, whatever it holds.
        if only_stars(written) {
            return literal(&self.s, true, at);
        }
        // After a stage that makes other rows there is no event to search.
        let Some(row) = self.event(cols, at) else {
            let r = self.boxed_test(at, "free text", Why::Unsupported, cols);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies true_when(w, r, s, meaning::free_text(q, written@, Case::Exact, at)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                }
            }
            return r;
        };
        proof_decl! { let ghost searched = row; }
        let r = self.contains_row(row, written, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, r, s, meaning::free_text(q, written@, Case::Exact, at)) by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_event_values(q);
                assert(worth(w, searched, s, event_value(q)));
            }
        }
        r
    }

    /// A parameter searched for in the event.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, meaning::free_text(q, parameter_text(q, *of), Case::Exact, at)),
    )]
    fn free_parameter(&self, of: &reading::Parameter, cols: &Columns, at: ByteSpan) -> Predicate {
        let any = literal(&self.s, true, at);
        let default = match &of.default {
            Some(default) if !only_stars(default.as_str()) => default.as_str(),
            _ => {
                proof! {
                    assert forall|q: Asked| meaning::all_stars(#[trigger] parameter_text(q, *of)) by {
                        reveal_strlit("*");
                    }
                }
                return any;
            }
        };
        let stated = match self.event(cols, at) {
            // Where the event is gone, the default is a box.
            None => self.boxed_test(at, "free text", Why::Unsupported, cols),
            Some(row) => {
                proof_decl! { let ghost searched = row; }
                let found = self.contains_row(row, default, at);
                proof_decl! { let ghost inner = found; }
                let found = found.from(From::Default);
                proof_decl! { let ghost defaulted = found; }
                let found = put(&self.s, found, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies true_when(w, found, s, meaning::free_text(q, default@, Case::Exact, at)) by {
                        lemma_seen(self.place(*cols), q, w, s);
                        lemma_event_values(q);
                        assert(worth(w, searched, s, event_value(q)));
                        lemma_as_marked(w, defaulted, inner, s, meaning::free_text(q, default@, Case::Exact, at));
                        lemma_as_written(w, found, defaulted, s, meaning::free_text(q, default@, Case::Exact, at));
                    }
                }
                found
            }
        };
        proof_decl! { let ghost (first, second) = (stated, any); }
        let r = self.either_test("parameter_default", stated, any, cols, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, r, s, meaning::free_text(q, parameter_text(q, *of), Case::Exact, at)) by {
                lemma_seen(self.place(*cols), q, w, s);
                reveal_strlit("*");
                if other(q, "parameter_default"@) {
                    assert(meaning::all_stars("*"@));
                    assert(true_when(w, second, s, true));
                } else {
                    assert(true_when(w, first, s, meaning::free_text(q, default@, Case::Exact, at)));
                }
            }
        }
        r
    }

    /// A regular expression searched for in any value of the event.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r.test, s, free(q, Operand::Regex(*of), at)),
    )]
    fn free_regex(&self, of: &reading::Regex, cols: &Columns, at: ByteSpan) -> Cond {
        let Some(re) = literal_regexp(of) else {
            let r = self.boxed_test(at, "regex", Why::Unsupported, cols);
            return Cond::of(r);
        };
        let Some(row) = self.event(cols, at) else {
            let r = self.boxed_test(at, "free text", Why::Unsupported, cols);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies true_when(w, r, s, free(q, Operand::Regex(*of), at)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                }
            }
            return Cond::of(r);
        };
        proof_decl! { let ghost searched = row; }
        let test = self.regex_test(row, &re, false);
        let extracts = self.free_captures(&re, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, test, s, free(q, Operand::Regex(*of), at)) by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_event_values(q);
                let v = event_value(q);
                assert(worth(w, searched, s, v));
                assert(true_when(w, test, s, found_in(q, v, of.pattern@, of.flags@)));
                assert(found_in(q, v, of.pattern@, of.flags@) == some_found(q, listed(one(v)), *of));
            }
        }
        Cond { test, extracts }
    }

    /// The named groups of a free-text expression, which come from
    /// `@rawstring` where it matches there.
    // unproved(pending #5245): what the columns of named groups hold.
    #[verus_spec()]
    fn free_captures(&self, re: &Regexp, at: ByteSpan) -> Vec<(String, Term)> {
        let mut r = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= re.groups@.len(),
            decreases re.groups@.len() - i
        ))]
        while i < re.groups.len() {
            let from = term(&self.s, Term::field(RAW, None), at);
            let captured = term(&self.s, self.capture(from, re, re.groups[i].1), at);
            let test = self.regex_test(term(&self.s, Term::field(RAW, None), at), re, false);
            let test = put(&self.s, test, at);
            let elsewhere = term(&self.s, Term::any(&self.unknown("free_text_capture")), at);
            let chosen = Term::choose(vec![(test, captured)], Some(elsewhere));
            r.push((re.groups[i].0.clone(), term(&self.s, chosen, at)));
            i += 1;
        }
        r
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// A filter as a predicate.
    #[verus_spec(r =>
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r.test, s, holds(q, *filter, old(self).depth as nat)),
            // A `not` that is read as one has two values.
            filter.is is Not && old(self).depth < DEPTH ==>
                forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                    two_when(w, r.test, s, holds(q, *filter, old(self).depth as nat)),
        decreases meaning::room(old(self).depth as nat),
    )]
    pub(super) fn condition(&mut self, filter: &reading::Filter, cols: &Columns) -> Cond {
        let at = filter.at;
        proof_decl! {
            let ghost was = *self;
            let ghost depth = old(self).depth as nat;
        }
        if self.depth >= DEPTH {
            let test = self.boxed_test(at, "filter", Why::Unsupported, cols);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] was.place(*cols).sees(q, w, s)
                    implies true_when(w, test, s, holds(q, *filter, depth)) by {
                    assert(holds(q, *filter, depth) == unsaid(q, "filter"@, filter.at));
                }
            }
            return Cond::of(test);
        }
        self.depth += 1;
        let cond = match &filter.is {
            Asks::And(parts) | Asks::Or(parts) => {
                let both = matches!(filter.is, Asks::And(_));
                self.connective(parts, both, cols)
            }
            // A test that is negated adds no column.
            Asks::Not(operand) => Cond::of(self.negation(operand, cols)),
            Asks::Field(field) => self.field_filter(field, cols, at),
            Asks::Free(value) => self.free_text(value, cols, at),
            Asks::Bool(is) => {
                let test = Predicate::literal(if *is { Truth::True } else { Truth::False });
                proof! {
                    assert forall|w: World, s: Scope| true_when(w, test, s, *is) by {
                        assert forall|p: means::Predicate| #[trigger] says(test.formal(), p)
                            implies tells(w, p, s, *is) by {
                            lemma_literal_tells(w, if *is { Truth::True } else { Truth::False }, s);
                        }
                    }
                }
                Cond::of(test)
            }
            Asks::Deep | Asks::Broken => {
                Cond::of(self.boxed_test(at, "filter", Why::Unsupported, cols))
            }
        };
        self.depth -= 1;
        proof_decl! { let ghost made = cond.test; }
        let test = put(&self.s, cond.test, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] was.place(*cols).sees(q, w, s)
                implies true_when(w, test, s, holds(q, *filter, depth)) by {
                assert(true_when(w, made, s, holds(q, *filter, depth)));
            }
            if filter.is is Not {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] was.place(*cols).sees(q, w, s)
                    implies two_when(w, test, s, holds(q, *filter, depth)) by {
                    assert(two_when(w, made, s, holds(q, *filter, depth)));
                }
            }
        }
        Cond {
            test,
            extracts: cond.extracts,
        }
    }

    /// `not` of a filter: what is in it, one level below `not` itself.
    #[verus_spec(r =>
        requires
            0 < old(self).depth <= DEPTH,
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                two_when(w, r, s, !holds(q, *operand, (old(self).depth + 1) as nat)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, !holds(q, *operand, (old(self).depth + 1) as nat)),
        decreases meaning::room((old(self).depth - 1) as nat), 0nat,
    )]
    fn negation(&mut self, operand: &reading::Filter, cols: &Columns) -> Predicate {
        let of = operand.at;
        proof_decl! {
            let ghost was = *self;
            let ghost below = (old(self).depth + 1) as nat;
        }
        // It is two nodes, so it counts for two.
        self.depth += 1;
        let inner = self.condition(operand, cols).test;
        self.depth -= 1;
        proof_decl! { let ghost given = inner; }
        // A `not` under a `not` has two values already, and one node less
        // keeps a long chain of them shallow. At the limit it is a box.
        let inner = if matches!(operand.is, Asks::Not(_)) && self.depth + 1 < DEPTH {
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] was.place(*cols).sees(q, w, s)
                    implies two_when(w, inner, s, holds(q, *operand, below)) by {}
            }
            inner
        } else {
            let settled = Predicate::settle(inner);
            proof_decl! { let ghost made = settled; }
            let r = put(&self.s, settled, of);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] was.place(*cols).sees(q, w, s)
                    implies two_when(w, r, s, holds(q, *operand, below)) by {
                    lemma_settled(w, given, made, s, holds(q, *operand, below));
                }
            }
            r
        };
        proof_decl! { let ghost settled = inner; }
        let r = Predicate::not(inner);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] was.place(*cols).sees(q, w, s)
                implies two_when(w, r, s, !holds(q, *operand, below)) && true_when(w, r, s, !holds(q, *operand, below)) by {
                lemma_negated(w, settled, r, s, holds(q, *operand, below));
            }
        }
        r
    }

    /// `and` or `or` of some filters, one level below it.
    #[verus_spec(r =>
        requires
            0 < old(self).depth <= DEPTH,
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r.test, s, if both {
                    all_hold(q, parts@, old(self).depth as nat)
                } else {
                    some_holds(q, parts@, old(self).depth as nat)
                }),
        decreases meaning::room((old(self).depth - 1) as nat), 0nat,
    )]
    fn connective(&mut self, parts: &[reading::Filter], both: bool, cols: &Columns) -> Cond {
        proof_decl! {
            let ghost was = *self;
            let ghost depth = old(self).depth as nat;
        }
        let mut tests = Vec::new();
        let mut extracts = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                tests@.len() == i,
                self.as_before(was),
                was == *old(self),
                0 < was.depth <= DEPTH,
                depth == was.depth,
                forall|j: int, q: Asked, w: World, s: Scope| 0 <= j < i && #[trigger] was.place(*cols).sees(q, w, s) ==>
                    #[trigger] true_when(w, tests@[j], s, holds(q, parts@[j], depth)),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            let mut cond = self.condition(&parts[i], cols);
            tests.push(cond.test);
            extracts.append(&mut cond.extracts);
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let test = if both {
            Predicate::all(tests)
        } else {
            Predicate::some_of(tests)
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] was.place(*cols).sees(q, w, s)
                implies true_when(w, test, s, if both { all_hold(q, parts@, depth) } else { some_holds(q, parts@, depth) }) by {
                let hold = Seq::new(parts@.len(), |j: int| holds(q, parts@[j], depth));
                assert(each_when(w, given, s, hold));
                lemma_connected(w, test, given, both, s, hold);
                lemma_of_each(q, parts@, depth, hold);
            }
        }
        Cond { test, extracts }
    }
}

verus! {

/// Whether each of some filters holds.
pub(super) closed spec fn all_hold(q: Asked, of: Seq<reading::Filter>, depth: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> holds(q, #[trigger] of[i], depth)
}

/// Whether one of them does.
pub(super) closed spec fn some_holds(q: Asked, of: Seq<reading::Filter>, depth: nat) -> bool {
    exists|i: int| 0 <= i < of.len() && holds(q, #[trigger] of[i], depth)
}

/// The same, told of each in turn.
proof fn lemma_of_each(q: Asked, of: Seq<reading::Filter>, depth: nat, hold: Seq<bool>)
    requires
        hold.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] hold[i] == holds(q, of[i], depth),
    ensures
        all_hold(q, of, depth) == (forall|i: int| 0 <= i < hold.len() ==> #[trigger] hold[i]),
        some_holds(q, of, depth) == (exists|i: int| 0 <= i < hold.len() && #[trigger] hold[i]),
{
    if forall|i: int| 0 <= i < hold.len() ==> #[trigger] hold[i] {
        assert forall|i: int| 0 <= i < of.len() implies holds(q, #[trigger] of[i], depth) by {
            assert(hold[i]);
        }
    }
    if all_hold(q, of, depth) {
        assert forall|i: int| 0 <= i < hold.len() implies #[trigger] hold[i] by {
            assert(holds(q, of[i], depth));
        }
    }
    if exists|i: int| 0 <= i < hold.len() && #[trigger] hold[i] {
        let i = choose|i: int| 0 <= i < hold.len() && #[trigger] hold[i];
        assert(holds(q, of[i], depth));
    }
    if some_holds(q, of, depth) {
        let i = choose|i: int| 0 <= i < of.len() && holds(q, #[trigger] of[i], depth);
        assert(hold[i]);
    }
}

/// Whether a predicate is true or false, never unknown, and true exactly when
/// `holds`, wherever in the module it stands.
pub(super) closed spec fn two(w: World, p: means::Predicate, at: Scope, holds: bool) -> bool {
    forall|here: Scope| #[trigger]
        alike(here, at) ==> pred(w, p, here) == Ok::<Truth, Stop>(
            if holds {
                Truth::True
            } else {
                Truth::False
            },
        )
}

/// The same of a predicate of a draft.
pub(super) closed spec fn two_when(w: World, of: Predicate, at: Scope, holds: bool) -> bool {
    forall|p: means::Predicate| #[trigger] says(of.formal(), p) ==> two(w, p, at, holds)
}

/// What is settled has two values.
proof fn lemma_settled(w: World, of: Predicate, settled: Predicate, at: Scope, holds: bool)
    requires
        true_when(w, of, at, holds),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                of.formal(),
                *q,
            )),
    ensures
        two_when(w, settled, at, holds),
{
    assert forall|p: means::Predicate| #[trigger] says(settled.formal(), p) implies two(
        w,
        p,
        at,
        holds,
    ) by {
        let of_it = *p->Settle_0;
        assert(tells(w, of_it, at, holds));
        reveal(tells);
        assert forall|here: Scope| #[trigger] alike(here, at) implies pred(w, p, here) == Ok::<
            Truth,
            Stop,
        >(
            if holds {
                Truth::True
            } else {
                Truth::False
            },
        ) by {
            lemma_pred(w, p, here);
        }
    }
}

/// `not` of what has two values has the other one.
proof fn lemma_negated(w: World, of: Predicate, negated: Predicate, at: Scope, holds: bool)
    requires
        two_when(w, of, at, holds),
        forall|p: means::Predicate| #[trigger]
            says(negated.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                of.formal(),
                *q,
            )),
    ensures
        two_when(w, negated, at, !holds),
        true_when(w, negated, at, !holds),
{
    assert forall|p: means::Predicate| #[trigger] says(negated.formal(), p) implies two(
        w,
        p,
        at,
        !holds,
    ) && tells(w, p, at, !holds) by {
        let of_it = *p->Not_0;
        assert(two(w, of_it, at, holds));
        assert forall|here: Scope| #[trigger] alike(here, at) implies pred(w, p, here) == Ok::<
            Truth,
            Stop,
        >(
            if !holds {
                Truth::True
            } else {
                Truth::False
            },
        ) by {
            lemma_pred(w, p, here);
        }
        reveal(tells);
    }
}

/// A list of parts that are each true when they should be.
proof fn lemma_connected(
    w: World,
    made: Predicate,
    of: Seq<Predicate>,
    both: bool,
    at: Scope,
    hold: Seq<bool>,
)
    requires
        each_when(w, of, at, hold),
        forall|p: means::Predicate| #[trigger]
            says(made.formal(), p) ==> if both {
                p matches means::Predicate::All(ps) && each_says(of, ps)
            } else {
                p matches means::Predicate::Any(ps) && each_says(of, ps)
            },
    ensures
        true_when(
            w,
            made,
            at,
            if both {
                forall|j: int| 0 <= j < hold.len() ==> #[trigger] hold[j]
            } else {
                exists|j: int| 0 <= j < hold.len() && #[trigger] hold[j]
            },
        ),
{
    let whole = if both {
        forall|j: int| 0 <= j < hold.len() ==> #[trigger] hold[j]
    } else {
        exists|j: int| 0 <= j < hold.len() && #[trigger] hold[j]
    };
    assert forall|p: means::Predicate| #[trigger] says(made.formal(), p) implies tells(
        w,
        p,
        at,
        whole,
    ) by {
        if both {
            let ps = p->All_0;
            lemma_each_when(w, of, ps, at, hold);
            lemma_all_tells(w, ps, at, hold);
            assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == whole);
        } else {
            let ps = p->Any_0;
            lemma_each_when(w, of, ps, at, hold);
            lemma_any_tells(w, ps, at, hold);
            assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == whole);
        }
    }
}

} // verus!

/// Where a text starts and ends without the stars at its ends.
#[verus_spec(r =>
    ensures
        r.0 <= r.1 <= letters@.len(),
        forall|i: int| 0 <= i < r.0 ==> #[trigger] letters@[i] == '*',
        forall|i: int| r.1 <= i < letters@.len() ==> #[trigger] letters@[i] == '*',
        r.0 < r.1 ==> letters@[r.0 as int] != '*',
        r.0 == r.1 ==> meaning::all_stars(letters@),
)]
fn trimmed(letters: &[char]) -> (usize, usize) {
    let mut from = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= letters@.len(),
            forall|i: int| 0 <= i < from ==> #[trigger] letters@[i] == '*',
        decreases letters@.len() - from
    ))]
    while from < letters.len() && letters[from] == '*' {
        from += 1;
    }
    let mut to = letters.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to <= letters@.len(),
            forall|i: int| to <= i < letters@.len() ==> #[trigger] letters@[i] == '*',
            from < letters@.len() ==> letters@[from as int] != '*',
        decreases to
    ))]
    while to > from && letters[to - 1] == '*' {
        to -= 1;
    }
    (from, to)
}

/// Whether a text is `*` alone.
#[verus_spec(r => ensures r == (of@ == "*"@))]
fn is_star(of: &str) -> bool {
    proof! { reveal_strlit("*"); }
    let letters = characters(of);
    let r = letters.len() == 1 && letters[0] == '*';
    proof! {
        if r {
            assert(of@ =~= "*"@);
        }
    }
    r
}

/// Whether a text is `*` alone or several, or nothing.
#[verus_spec(r => ensures r == meaning::all_stars(of@))]
fn only_stars(of: &str) -> bool {
    let letters = characters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            letters@ == of@,
            i <= letters@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] letters@[k] == '*',
        decreases letters@.len() - i
    ))]
    while i < letters.len() {
        if letters[i] != '*' {
            proof! { assert(of@[i as int] != '*'); }
            return false;
        }
        i += 1;
    }
    true
}

/// A sign as the query writes it, `like` in lower case.
// unproved(no-promise): a sentence of what it gives would be this table again.
#[verus_spec()]
fn word(sign: Sign) -> &'static str {
    match sign {
        Sign::Eq => "=",
        Sign::Ne => "!=",
        Sign::Like => "like",
        Sign::Lt => "<",
        Sign::Le => "<=",
        Sign::Gt => ">",
        Sign::Ge => ">=",
    }
}

verus! {

/// What the event is read as where it is still there: every value of the row, or
/// what the column that keeps them holds.
pub(super) closed spec fn event_value(q: Asked) -> Value {
    if q.cols.event is Kept {
        read(q, "$event"@)
    } else {
        Value::List(leaves(Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0)))))
    }
}

/// Its elements are the values that free text reads.
proof fn lemma_event_values(q: Asked)
    requires
        !(q.cols.event is Lost),
    ensures
        sent(q) == Some(listed(one(event_value(q)))),
{
    if q.cols.event is Kept {
        lemma_one_is_settled(column(Value::Map(q.row), "$event"@));
    } else {
        let row = Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0)));
        let of = leaves(row);
        lemma_leaves_are_flat(row);
        assert(sent(q) matches Some(x) && x =~= of) by {
            assert(q.row.filter(|c: (Text, Value)| !own(c.0)) =~= row->Map_0);
        }
        if of.len() == 1 {
            assert(!(of[0] is List));
            assert(one(Value::List(of)) == of[0]) by {
                reveal_with_fuel(one, 3);
            }
            assert(listed(of[0]) =~= of);
        }
    }
}

/// The row as a term has that value.
proof fn lemma_row_value(w: World, asked: Term, of: Term, q: Asked, s: Scope)
    requires
        forall|x: means::Term| #[trigger] says_term(asked.formal(), x) ==> x == means::Term::Row,
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> says_term(asked.formal(), x),
        q.row == s.row,
        q.cols.event is Row,
    ensures
        worth(w, of, s, event_value(q)),
{
    lemma_row_gives(w, s);
    assert(q.row.filter(|c: (Text, Value)| !own(c.0)) =~= s.row.filter(
        |c: (Text, Value)| !own(c.0),
    ));
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        s,
        event_value(q),
    ) by {
        assert(says_term(asked.formal(), x));
    }
}

/// An open value of the run is one string.
proof fn lemma_open_number(w: World, asked: Term, of: Term, s: Scope, name: Text)
    requires
        vendors(w.env),
        forall|x: means::Term| #[trigger]
            says_term(asked.formal(), x) ==> (x matches means::Term::Open(open) && open.id == name
                && open.candidates is None),
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> says_term(asked.formal(), x),
    ensures
        worth(w, of, s, (w.env.opened)(name).value),
        one_string((w.env.opened)(name).value),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        s,
        (w.env.opened)(name).value,
    ) by {
        assert(says_term(asked.formal(), x));
        lemma_any_value(w, x->Open_0, s);
    }
}

/// What a predicate tells, it tells with the operator written beside it.
proof fn lemma_as_dressed(w: World, r: Predicate, made: Predicate, s: Scope, holds: bool)
    requires
        dressed(r.formal(), made.formal()),
        true_when(w, made, s, holds),
    ensures
        true_when(w, r, s, holds),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies says(
        made.formal(),
        p,
    ) by {
        lemma_dressed(r.formal(), made.formal(), p);
    }
}

/// What a predicate tells, it tells with who wrote it beside it.
proof fn lemma_as_marked(w: World, r: Predicate, made: Predicate, s: Scope, holds: bool)
    requires
        get(made.formal(), "from"@) is None,
        put_in(made.formal(), "from"@, From::Default.formal(), r.formal()),
        true_when(w, made, s, holds),
    ensures
        true_when(w, r, s, holds),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies says(
        made.formal(),
        p,
    ) by {
        lemma_marked(r.formal(), made.formal(), From::Default.formal(), p);
    }
}

/// What a predicate tells, it tells as it was written.
proof fn lemma_as_written(w: World, r: Predicate, made: Predicate, s: Scope, holds: bool)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(made.formal(), p),
        true_when(w, made, s, holds),
    ensures
        true_when(w, r, s, holds),
{
}

/// `field = *` asks only that the field is there.
proof fn lemma_star_filter(of: Place, q: Asked, w: World, s: Scope, name: Text, sign: Sign)
    requires
        of.sees(q, w, s),
        sign is Eq || sign is Ne || sign is Like,
    ensures
        text_filter(q, name, sign, "*"@) == (there(field(q, name)) != (sign is Ne)),
{
    reveal_strlit("*");
    let v = field(q, name);
    lemma_field_seen(of, q, w, s, name);
    assert(meaning::all_stars("*"@));
    if sign is Like {
        assert(meaning::anywhere("*"@) =~= text::stars(3));
        text::lemma_asks_any(3);
        lemma_one_is_settled(v);
        assert(as_text(v) is Some <==> there(v));
    }
}

/// The glob `*` matches every text.
proof fn lemma_star_matches()
    ensures
        forall|s: Text| #[trigger] matched(s, pieces("*"@, Wildcards::Star, Case::Exact)),
{
    reveal_strlit("*");
    assert("*"@ =~= text::stars(1));
    assert("*"@.skip(1).len() == 0);
    assert(pieces("*"@, Wildcards::Star, Case::Exact) =~= meaning::pieces(
        text::stars(1),
        Case::Exact,
    )) by {
        reveal_with_fuel(pieces, 3);
    }
    text::lemma_asks_any(1);
}

/// The glob `*` meets every text.
proof fn lemma_star_compare(e: Env, own: Map<Text, Text>, op: Op, v: Value)
    requires
        op matches Op::Glob(c, wildcards) && c.formal() == Case::Exact.formal()
            && wildcards is Star,
        one_string(v),
    ensures
        (compare(
            e,
            own,
            asking(meant(op), Case::Exact, Some(As::Str)),
            v,
            Value::Str("*"@),
        ) is True) == there(v),
{
    lemma_star_matches();
    lemma_text_compare(e, own, op, v, "*"@);
}

/// The glob `*` holds where there is a value, and negated where there is none.
// Its own query: a new module of the crate (`texts::java`) tips it past its limit in the shared one.
#[verifier::spinoff_prover]
proof fn lemma_star_tells(
    w: World,
    p: means::Predicate,
    of: Term,
    op: Op,
    given: Seq<Term>,
    how: How,
    at: Scope,
    v: Value,
)
    requires
        made_so(p, of, op, given, how),
        op matches Op::Glob(c, wildcards) && c.formal() == Case::Exact.formal()
            && wildcards is Star,
        given.len() == 1,
        worth(w, of, at, v),
        worth(w, given[0], at, Value::Str("*"@)),
        one_string(v),
        !how.all,
        how.every is None,
        how.converted == Some(As::Str),
        how.missing == if how.negated {
            Truth::True
        } else {
            Truth::False
        },
    ensures
        tells(w, p, at, there(v) != how.negated),
{
    let t = p->Test_0;
    Case::Exact.lemma_reads();
    Wildcards::Star.lemma_reads();
    assert(op_says(op, t.op));
    assert(case_says(op, t.case));
    let u = Value::Str("*"@);
    let values = seq![u];
    assert forall|i: int| 0 <= i < given.len() implies worth(
        w,
        #[trigger] given[i],
        at,
        values[i],
    ) by {}
    lemma_made_so_tells(w, p, of, op, given, how, at, v, values);
    lemma_one_passes(w.env, w.module.tokenizers, t.op, Case::Exact, how, v, u);
    lemma_star_compare(w.env, w.module.tokenizers, op, v);
    assert(t.op == meant(op));
}

/// A search of the values of the event holds where the text of one is so.
proof fn lemma_search_tells(
    w: World,
    p: means::Predicate,
    of: Term,
    op: Op,
    given: Seq<Term>,
    at: Scope,
    v: Value,
    x: Text,
)
    requires
        made_so(p, of, op, given, as_texts(false, Truth::False)),
        match op {
            Op::Contains(c) => c.formal() == Case::Exact.formal(),
            Op::Glob(c, wildcards) => c.formal() == Case::Exact.formal() && wildcards is Star,
            _ => false,
        },
        given.len() == 1,
        worth(w, of, at, v),
        worth(w, given[0], at, Value::Str(x)),
    ensures
        tells(w, p, at, some_so(listed(one(v)), meant_search(op), x)),
{
    hide(compare);
    let t = p->Test_0;
    Case::Exact.lemma_reads();
    Wildcards::Star.lemma_reads();
    assert(op_says(op, t.op));
    assert(case_says(op, t.case));
    let u = Value::Str(x);
    let values = seq![u];
    assert forall|i: int| 0 <= i < given.len() implies worth(
        w,
        #[trigger] given[i],
        at,
        values[i],
    ) by {}
    lemma_made_so_tells(w, p, of, op, given, as_texts(false, Truth::False), at, v, values);
    lemma_any_passes(w.env, w.module.tokenizers, t.op, Case::Exact, v, x);
    let all = listed(one(v));
    assert forall|i: int| 0 <= i < all.len() implies (compare(
        w.env,
        w.module.tokenizers,
        asking(t.op, Case::Exact, Some(As::Str)),
        #[trigger] all[i],
        u,
    ) is True) == text_is(all[i], meant_search(op), x) by {
        lemma_text_compare(w.env, w.module.tokenizers, op, all[i], x);
    }
}

/// The operator that a search is read as.
spec fn meant_search(op: Op) -> means::Op {
    if op is Contains {
        means::Op::Contains
    } else {
        means::Op::Glob(means::Choice::Set(Wildcards::Star))
    }
}

/// Whether the text of one of some values is so beside a written one.
spec fn some_so(of: Seq<Value>, op: means::Op, x: Text) -> bool {
    exists|i: int| 0 <= i < of.len() && text_is(#[trigger] of[i], op, x)
}

/// A test that asks of each text what a pattern does finds what `meaning` finds.
proof fn lemma_searched(of: Seq<Value>, op: means::Op, x: Text, p: Text)
    requires
        forall|s: Text| #[trigger]
            matched(s, meaning::pieces(p, Case::Exact)) == match op {
                means::Op::Contains => contains(s, x),
                _ => matched(s, pieces(x, Wildcards::Star, Case::Exact)),
            },
        op is Contains || op is Glob,
    ensures
        some_so(of, op, x) == some_matches(of, p, Case::Exact),
{
    assert forall|i: int| 0 <= i < of.len() implies text_is(#[trigger] of[i], op, x)
        == text_matches(of[i], p, Case::Exact) by {
        if let Some(s) = as_text(of[i]) {
            assert(fold(Case::Exact, s) == s);
            assert(matched(s, meaning::pieces(p, Case::Exact)) == match op {
                means::Op::Contains => contains(s, x),
                _ => matched(s, pieces(x, Wildcards::Star, Case::Exact)),
            });
        }
    }
}

/// A text without the stars at its ends.
proof fn lemma_trimmed(of: Text, from: int, to: int)
    requires
        0 <= from < to <= of.len(),
        forall|i: int| 0 <= i < from ==> #[trigger] of[i] == '*',
        forall|i: int| to <= i < of.len() ==> #[trigger] of[i] == '*',
        of[from] != '*',
    ensures
        !meaning::all_stars(of),
        meaning::anywhere(of) == text::stars((from + 1) as nat) + of.subrange(from, to)
            + text::stars((of.len() - to + 1) as nat),
{
    assert(meaning::anywhere(of) =~= text::stars((from + 1) as nat) + of.subrange(from, to)
        + text::stars((of.len() - to + 1) as nat));
}

} // verus!
