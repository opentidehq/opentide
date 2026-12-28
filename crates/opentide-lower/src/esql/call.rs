//! A call of a function, by what its row says it lowers to.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Call, Expr, Kind, Says};
use opentide_mir::Kind as Is;

use super::arithmetic::within_32_bits;
#[cfg(verus_keep_ghost)]
use super::call_proof::{
    gives_list, gives_maybe_list, gives_term, gives_terms, is_mark, lemma_boxed_gives,
    lemma_same_term, lemma_word_of_cut, read_ty, reads_event, word_of,
};
use super::compared::converted;
use super::expr::{Lower, Stands, constant, pure, pure_of, some_of_it, terms, uppercase, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{
    all_proved, casts, covered, filled_row, fits, gives_box, gives_call, gives_expr, keeps, proved,
    steady, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::once::{bound, held, held_one};
use super::value::{Ty, Val};
use crate::fill::writes_again;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Constant, Op, Predicate, Term, Why, under};
use crate::profile::{Given, Lowers, Row, Signature, Template, asks};
use crate::texts::address::{addressed, as_own, every_ipv4};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_text_worth;
use crate::words::{Case, Dialect, Repeats, Span, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// A call of a function or an aggregate.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    pub(super) fn call(&mut self, call: &Call, at: ByteSpan, stands: Stands) -> Val {
        if matches!(call.kind, Kind::Unknown) {
            let args = self.arguments(&call.args, stands, Vec::new());
            let of = Boxed::new(&uppercase(&call.name), Why::Unresolved, args);
            return boxed_value(of);
        }
        if matches!(call.kind, Kind::Aggregate) && self.aggs.is_some() {
            return self.aggregated(&call.name, &call.args, at, stands);
        }
        self.function(&call.name, &call.args, at, stands)
    }

    /// The arguments of a box, in order, after those it already has.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn arguments(
        &mut self,
        of: &[Expr],
        stands: Stands,
        mut arguments: Vec<Argument>,
    ) -> Vec<Argument> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                keeps(*old(self), *self),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let one = self.argument(&of[i], stands);
            arguments.push(one);
            i += 1;
        }
        arguments
    }

    /// An argument of a box.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn argument(&mut self, expr: &Expr, stands: Stands) -> Argument {
        Argument::Of(self.argument_term(expr, stands))
    }

    /// The term of an argument of a box: the value of a part of the query, and
    /// the text of `*` and of a map of options as they are written.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(t =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) ==> gives_term(*old(self), t, *expr, stands),
    )]
    fn argument_term(&mut self, expr: &Expr, stands: Stands) -> Term {
        match &expr.says {
            Says::Star | Says::Options => {
                let text = self.of(expr.at);
                let t = Term::text(text.as_str());
                proof! {
                    assert forall|q: Asked, w: World, at: Scope|
                        #![trigger stays_worth(w, t, at, meaning::value(q, *expr))]
                        fits(*old(self), q, w, at) implies stays_worth(
                        w,
                        t,
                        at,
                        meaning::value(q, *expr),
                    ) by {
                        reveal_with_fuel(meaning::value, 2);
                        let said = meaning::source_at(q.text, expr.at);
                        assert(meaning::value(q, *expr) == Value::Str(said));
                        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::worth(
                            w,
                            t,
                            here,
                            Value::Str(said),
                        ) by {
                            lemma_text_worth(w, t, here, said);
                        }
                    }
                }
                t
            }
            _ => self.value(expr, stands).term,
        }
    }

    /// The terms of the arguments of a call, one for each.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(of@) ==> gives_terms(*old(self), r@, of@, stands),
    )]
    fn argument_terms(&mut self, of: &[Expr], stands: Stands) -> Vec<Term> {
        let mut terms: Vec<Term> = Vec::with_capacity(of.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                keeps(*old(self), *self),
                terms@.len() == i,
                all_proved(of@) ==> gives_terms(*old(self), terms@, of@.take(i as int), stands),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! { let ghost before = *self; }
            let t = self.argument_term(&of[i], stands);
            proof! {
                if all_proved(of@) {
                    assert(proved(of@[i as int]));
                    lemma_same_term(*old(self), before, t, of@[i as int], stands);
                }
            }
            terms.push(t);
            i += 1;
        }
        proof! { assert(of@.take(of@.len() as int) =~= of@); }
        terms
    }

    /// A box of a call: with what its row says of it, or, where the row is not
    /// of a box, as a function of what it reads that gives null where it fails.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            says is None && !reads_event(function@) && all_proved(args@) ==> gives_box(*old(self), r, function@, args@, stands)
                && r.ty is Unknown && !r.one,
    )]
    pub(super) fn boxed(
        &mut self,
        function: &str,
        args: &[Expr],
        says: Option<&Signature>,
        stands: Stands,
    ) -> Val {
        if says.is_none() && !reads_the_event(function) {
            let name = uppercase(function);
            let terms = self.argument_terms(args, stands);
            proof_decl! { let ghost given = terms@; }
            let term = crate::index::pure(&name, terms);
            let r = Val {
                term,
                ty: Ty::Unknown,
                one: false,
            };
            proof! {
                if all_proved(args@) {
                    lemma_boxed_gives(*old(self), r, function@, args@, given, stands);
                }
            }
            return r;
        }
        self.boxed_other(function, args, says, stands)
    }

    /// A box of a call that reads the event, or that its row says what it is.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn boxed_other(
        &mut self,
        function: &str,
        args: &[Expr],
        says: Option<&Signature>,
        stands: Stands,
    ) -> Val {
        let name = uppercase(function);
        let mut given = Vec::new();
        if says.is_none() && reads_the_event(function) {
            given.push(Argument::Row);
        }
        let args = self.arguments(args, stands, given);
        let of = match says {
            Some(says) => says.of(&name, args),
            None => {
                let mut of = pure_of(&name, args);
                // It reads the time of the run as well, as `now-1d` does.
                if reads_the_event(function) {
                    of.same_answer = Some(Repeats::Run);
                }
                of
            }
        };
        boxed_value(of)
    }

    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    pub(super) fn function(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        let profile = self.s.profile;
        let Some(row) = profile.row("function", function) else {
            return self.boxed(function, args, None, stands);
        };
        let options = has_options(args);
        match &row.lowers {
            Lowers::Box(says) => {
                let of = self.boxed(function, args, Some(says), stands);
                as_given(of, gives_of(row))
            }
            Lowers::Code(_) if !options => match self.coded(function, args, at, stands) {
                Some(of) => of,
                None => self.boxed(function, args, None, stands),
            },
            Lowers::Test(_) if function == "cidr_match" => match self.in_networks(args, stands) {
                Some(of) => of,
                None => self.boxed(function, args, None, stands),
            },
            Lowers::Term(_) if function == "exp" => match self.power_of_e(args, stands) {
                Some(of) => of,
                None => self.boxed(function, args, None, stands),
            },
            // A call of nothing is no term.
            Lowers::Term(_) | Lowers::Test(_)
                if !(options || args.is_empty() && function == "coalesce") =>
            {
                let values = self.values(args, stands);
                self.filled("function", function, function, values)
            }
            _ => self.boxed(function, args, None, stands),
        }
    }

    /// A row's expression over these arguments, or a box where they do not fit.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    pub(super) fn filled(&mut self, of: &str, name: &str, called: &str, args: Vec<Val>) -> Val {
        let profile = self.s.profile;
        let Some(row) = profile.row(of, name) else {
            return Val::one(Term::any(&self.unknown("mapping", None)), Ty::Unknown);
        };
        let args = as_taken(&row.takes, &args);
        let gives = gives_of(row);
        if (name == "ceil" || name == "floor")
            && args.len() == 1
            && let Some(as_it_is) = self.already_whole(&args[0])
        {
            return as_it_is;
        }
        if (name == "mv_min" || name == "mv_max")
            && args.len() == 1
            && let Some(plain) = filled_with(row, &args[0])
        {
            let rank = self.rank(&args[0]);
            let ty = args[0].ty;
            let (of, held) = held_one(&args[0]);
            let plain = if held.is_empty() {
                Some(plain)
            } else {
                filled_with(row, &of)
            };
            if let Some(plain) = plain {
                let term = rank.choose(plain, boxed_call(called, vec![of]));
                return Val::one(bound(term, held), ty);
            }
        }
        let ty = type_given(gives, &args);
        let one = !is_list(gives) && (!may_be_list(gives) || all_one(&args));
        // Arguments that are written again, where the row or the code here does.
        let again = matches!(&row.lowers, Lowers::Term(template) | Lowers::Test(template) if writes_again(template, args.len(), one));
        let (args, held) = if again {
            held(args)
        } else {
            (args, Vec::new())
        };
        if (name == "to_long" || name == "to_double")
            && args.len() == 1
            && matches!(args[0].ty, Ty::Time)
        {
            let of = since_1970(&args[0], name == "to_long");
            return Val {
                term: bound(of.term, held),
                ty: of.ty,
                one: of.one,
            };
        }
        let holes = holes_of(&args);
        let term = match (&row.lowers, row.fill(&holes)) {
            (Lowers::Test(template), Some(of)) if takes_all(template, holes.len()) => {
                Term::bool(Predicate::from_json(of))
            }
            (Lowers::Term(template), Some(of)) if takes_all(template, holes.len()) => {
                Term::from_json(of)
            }
            _ => boxed_call(called, args),
        };
        // A conversion that fails gives no element, and an empty list is null.
        let term = if matches!(row.lowers, Lowers::Term(_)) && maps(&term) {
            if one {
                Term::call("get", vec![term, whole(0)])
            } else {
                some_of_it(term, ty).term
            }
        } else {
            term
        };
        let ty = if matches!(row.lowers, Lowers::Test(_)) {
            Ty::Bool
        } else {
            ty
        };
        let term = bound(term, held);
        // Of `integer`s these two may leave 32 bits.
        let term = if (name == "abs" || name == "mv_sum") && matches!(ty, Ty::Int) {
            within_32_bits(term)
        } else {
            term
        };
        Val { term, ty, one }
    }

    /// A value that `CEIL`, `FLOOR` and `ROUND` leave as it is: a whole number,
    /// or a list of them.
    #[verus_spec(r =>
        ensures
            match r {
                    Some(v) => (of.ty is Int || of.ty is Long) && v.ty == of.ty && v.one == of.one
                        && v.term.formal() == of.term.formal(),
                    None => !(of.ty is Int || of.ty is Long),
                },
    )]
    pub(super) fn already_whole(&self, of: &Val) -> Option<Val> {
        match of.ty {
            Ty::Int | Ty::Long => Some(of.again()),
            _ => None,
        }
    }

    /// `CIDR_MATCH`. An IPv4 address is the IPv6 one it maps to, and a null
    /// network leaves the answer unknown. `None` for a network that only the engine
    /// reads, `fe80::1%eth0`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn in_networks(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.is_empty() {
            return None;
        }
        let mut given = vec![self.value(&args[0], stands)];
        let mut i = 1;
        while i < args.len() {
            let block = self.value(&args[i], stands);
            if matches!(block.ty, Ty::Null) {
                self.leave_all_out(args);
                return Some(constant(Constant::Missing, Ty::Null));
            }
            i += 1;
            let Some(own) = own_network(&block) else {
                given.push(block);
                continue;
            };
            if !addressed(&own) {
                return None;
            }
            if every_ipv4(&own) {
                given.push(constant(Constant::Text("0.0.0.0/0".to_owned()), Ty::Text));
            }
            given.push(constant(Constant::Text(own), Ty::Text));
        }
        Some(self.filled("function", "cidr_match", "cidr_match", given))
    }

    /// Leaves arguments out of the answer, which is null whatever they say.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn leave_all_out(&mut self, args: &[Expr]) {
        let mut i = 0;
        while i < args.len() {
            self.s
                .leave_out(args[i].outer, "the answer is null whatever it says");
            i += 1;
        }
    }

    /// `EXP`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn power_of_e(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 1 {
            return None;
        }
        let (of, held) = held_one(&self.value(&args[0], stands));
        // Past this it is infinite, which no number of a module is.
        let most = vec![Term::constant(Constant::Real(709.0))];
        let fits = Predicate::test(of.term.again(), Op::Le, most, Truth::False);
        let large = Term::boxed(pure("EXP", vec![of.term.again()]));
        let there = Predicate::present(of.term.again());
        let single = Term::call("size", vec![of.term.again()]);
        let single = Predicate::test(single, Op::Gt, vec![whole(1)], Truth::False);
        let is_large = Predicate::all(vec![there, Predicate::not(single)]);
        let term = Term::call("exp", vec![of.term]);
        let term = Term::choose(vec![(fits, term), (is_large, large)], None);
        Some(Val::one(bound(term, held), Ty::Double))
    }
}

/// A box as a value.
fn boxed_value(of: Boxed) -> Val {
    Val {
        term: Term::boxed(of),
        ty: Ty::Unknown,
        one: false,
    }
}

/// Whether a call names an option.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < args@.len() && (#[trigger] args@[i]).says is Options,
)]
fn has_options(args: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] args@[j]).says is Options),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if matches!(args[i].says, Says::Options) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a function reads more than its arguments: the event and the time of
/// the run.
#[verus_spec(r =>
    ensures
        r == reads_event(function@),
)]
fn reads_the_event(function: &str) -> bool {
    function == "kql" || function == "qstr" || function == "tbucket"
}

/// What a row says it gives, or nothing.
#[verus_spec(r =>
    ensures
        r@ == match row.gives {
            Some(g) => g@,
            None => Seq::<char>::empty(),
        },
)]
fn gives_of(row: &Row) -> &str {
    proof! { reveal_strlit(""); }
    match &row.gives {
        Some(gives) => gives.as_str(),
        None => "",
    }
}

/// Whether a mark ends the type of a row: `*`, `[` and `]`.
#[verus_spec(r =>
    ensures
        r == is_mark(c),
)]
fn marks(c: char) -> bool {
    c == '*' || c == '[' || c == ']'
}

/// The word of the type, without the marks of a list.
#[verus_spec(r =>
    ensures
        r@ == word_of(gives@),
)]
fn type_word(gives: &str) -> &str {
    let mut n = gives.unicode_len();
    proof! { assert(gives@.take(n as int) =~= gives@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= gives@.len(),
            word_of(gives@) == word_of(gives@.take(n as int)),
        decreases n,
    ))]
    while n > 0 && marks(gives.get_char(n - 1)) {
        proof! { lemma_word_of_cut(gives@, n as int); }
        n -= 1;
    }
    proof! { assert(gives@.take(n as int).len() == n); }
    gives.substring_char(0, n)
}

/// Whether it is a list: `[]`.
#[verus_spec(r =>
    ensures
        r == gives_list(gives@),
)]
fn is_list(gives: &str) -> bool {
    let n = gives.unicode_len();
    n >= 2 && gives.get_char(n - 2) == '[' && gives.get_char(n - 1) == ']'
}

/// Whether it may be a list: `*`, or `[]`.
#[verus_spec(r =>
    ensures
        r == gives_maybe_list(gives@),
)]
fn may_be_list(gives: &str) -> bool {
    let n = gives.unicode_len();
    n > 0 && (gives.get_char(n - 1) == '*' || gives.get_char(n - 1) == ']')
}

/// The box of a row, with the type and the number of values it gives.
#[verus_spec(r =>
    ensures
        r.term == of.term,
        r.ty == read_ty(word_of(gives@)),
        r.one == (gives@.len() > 0 && !gives_maybe_list(gives@)),
)]
fn as_given(of: Val, gives: &str) -> Val {
    let ty = Ty::read(type_word(gives));
    let one = gives.unicode_len() > 0 && !may_be_list(gives);
    Val {
        term: of.term,
        ty,
        one,
    }
}

/// Arguments, each as the type its row takes it as. The last type is that of
/// every argument after it.
// unproved(pending #5242)
fn as_taken(takes: &[String], args: &[Val]) -> Vec<Val> {
    let mut converted_to = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len() {
        let of = if takes.is_empty() {
            args[i].again()
        } else {
            let n = if i < takes.len() { i } else { takes.len() - 1 };
            converted(&args[i], Ty::read(&takes[n]))
        };
        converted_to.push(of);
        i += 1;
    }
    converted_to
}

/// The type of what a row gives over these arguments.
// unproved(pending #5242)
fn type_given(gives: &str, args: &[Val]) -> Ty {
    let word = type_word(gives);
    if word != "same" {
        return Ty::read(word);
    }
    // That of the first argument that has one.
    let mut i = 0;
    while i < args.len() {
        if !matches!(args[i].ty, Ty::Null) {
            return args[i].ty;
        }
        i += 1;
    }
    Ty::Null
}

/// Whether no argument holds a list.
// unproved(pending #5242)
fn all_one(args: &[Val]) -> bool {
    let mut i = 0;
    while i < args.len() {
        if !args[i].one {
            return false;
        }
        i += 1;
    }
    true
}

/// The arguments, for the holes of a row's template.
// unproved(pending #5242)
fn holes_of(args: &[Val]) -> Vec<Given> {
    let mut holes = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len() {
        holes.push(Given {
            term: args[i].term.again(),
            test: None,
        });
        i += 1;
    }
    holes
}

/// A row's template over one argument, where it fits.
// unproved(pending #5242)
fn filled_with(row: &Row, of: &Val) -> Option<Term> {
    let holes = vec![Given {
        term: of.term.again(),
        test: None,
    }];
    let filled = row.fill(&holes)?;
    Some(Term::from_json(filled))
}

/// Whether a template has a hole for each of so many arguments. One that leaves
/// an argument out does not stand for the call.
// unproved(pending #5242)
fn takes_all(template: &Template, given: usize) -> bool {
    let asks = asks(template);
    asks.rest || asks.least == given
}

/// The box of a call of these arguments.
fn boxed_call(called: &str, args: Vec<Val>) -> Term {
    Term::boxed(pure(&uppercase(called), terms(args)))
}

/// A network that is a text, as a module writes it.
fn own_network(block: &Val) -> Option<String> {
    block.text().map(as_own)
}

/// Whether a term converts each element of a list.
// unproved(pending #5242)
fn maps(of: &Term) -> bool {
    match under(of.draft(), "call") {
        Some(called) => matches!(&called.kind, Is::Str(call) if call == "list_map"),
        None => false,
    }
}

/// A date as its milliseconds. A time with more than those is a `date_nanos`,
/// which counts in nanoseconds.
// unproved(pending #5242)
fn since_1970(of: &Val, whole: bool) -> Val {
    let (to, name, ty) = if whole {
        ("int", "TO_LONG", Ty::Long)
    } else {
        ("real", "TO_DOUBLE", Ty::Double)
    };
    let says = Term::call("cast", vec![Term::element("v")]).with("to", "string");
    let date = Op::Regex(Choice::of(Case::Exact), Dialect::Re2, "", Span::Whole);
    let date = Predicate::test(
        says,
        date,
        vec![Term::text("[^.]*([.][0-9]{1,3})?Z")],
        Truth::False,
    );
    let count = Term::call("cast", vec![Term::element("v")])
        .with("to", to)
        .with("unit", "1ms");
    let count = if whole {
        count.with("fraction", "floor")
    } else {
        count
    };
    let each = Term::choose(
        vec![(date, count)],
        Some(Term::boxed(pure(name, vec![Term::element("v")]))),
    );
    let all = Term::call("list_map", vec![of.term.again()])
        .with("as", "v")
        .with("do", each);
    Val {
        term: if of.one {
            Term::call("get", vec![all, Term::constant(Constant::Int(0))])
        } else {
            some_of_it(all, ty).term
        },
        ty,
        one: of.one,
    }
}
