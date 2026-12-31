//! `in`: a value in a reference list or in a column of a data table.
//!
//! What is proved: where [`covered`] holds, `in` is true exactly when a row of the
//! list has the value, a pattern that is found in it or a network it is in, and a
//! column whose type the query does not say is compared as the type that is taken.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network, lemma_compared_ones, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value as Given, column as column_of, lemma_one_is_settled, listed, one,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Elements;
use opentide_yaral::reading::{Kind, Part, Within};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::NEST;
#[cfg(verus_keep_ghost)]
use super::boxes::simple;
#[cfg(verus_keep_ghost)]
use super::compare::{sided, single};
#[cfg(verus_keep_ghost)]
use super::expr::{covered_plain, gives_truth, ready};
#[cfg(verus_keep_ghost)]
use super::fits::fits;
use super::kinds::Typed;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    atom, cell, column_type, column_within, depth_limit, eaches, eaches_of, found_among, holds,
    member, tested as holds_tested, typing, value_in as meant,
};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term, Unknown, Value, list, object, text};
use crate::lookup::{above_zero, counted, zero};
#[cfg(verus_keep_ghost)]
use crate::lookup::{is_zero, many, passes_rows};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, dressed, lemma_dressed, lemma_dressed_term, lemma_open_all, op_says,
    open_json, says, says_term,
};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{against, asking, lemma_made_so_tells, passes};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_param_gives;
#[cfg(verus_keep_ghost)]
use crate::told::lookup::{lemma_some_passed, rows_of};
#[cfg(verus_keep_ghost)]
use crate::told::many::{lemma_several_tell, picked};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, tells, true_when, worth};
use crate::words::{Case, Dialect, Span, Truth};

#[verus_verify]
impl Lowering<'_, '_> {
    /// `in` as a test. Proved where [`covered`] holds.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            covered(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 7nat,
    )]
    pub(super) fn within_list(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.within_of(expr, ctx, depth)
    }

    /// `in` that has no `any` or `all`, or whose element stands.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            covered(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 6nat,
    )]
    pub(super) fn within_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        let Kind::In(left, within, right, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        let (left, right): (&Part, &Part) = (left, right);
        // The type of a column of a data table is a setting of the table.
        let (name, column, settled) = match &right.is {
            Kind::List(name) => (name.clone(), "value".to_owned(), true),
            Kind::Column(table, column) => (table.clone(), column.clone(), false),
            _ => return self.boxed_truth(expr, ctx),
        };
        let nocase = *nocase;
        let case = match self.typed(left) {
            Typed::Text => self.case_of(nocase, None),
            Typed::Plain | Typed::Enum(_) => None,
        };
        let value = self.value(left, ctx, depth + 1);
        proof_decl! { let ghost told = value; }
        let how = Asks {
            within: *within,
            settled,
            nocase,
            case,
        };
        let meets = self.row_test(how, &name, &column, at);
        proof_decl! { let ghost test = meets; }
        let found = counted(self.session, &name, vec![column], meets, value, at);
        proof_decl! { let ghost bare = found; }
        let found = found.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost count = found; }
        let nothing = zero();
        proof_decl! { let ghost bare_zero = nothing; }
        let nothing = nothing.at(self.session.place(at), self.session.via());
        proof! {
            assert(is_zero(nothing)) by {
                assert forall|w: World, here: Scope| #[trigger] worth(w, nothing, here, Given::Int(0)) by {
                    assert(worth(w, bare_zero, here, Given::Int(0)));
                    assert forall|x: means::Term| #[trigger] says_term(nothing.formal(), x)
                        implies gives(w, x, here, Given::Int(0)) by {
                        lemma_dressed_term(nothing.formal(), bare_zero.formal(), x);
                    }
                }
            }
        }
        let r = above_zero(self.session, found, nothing, at);
        proof! {
            if covered(*expr, depth as nat) && old(self).quantified is None {
                let below = depth as nat + 1;
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                        implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    let v = meant(q, *left, below, None);
                    assert(ready(*old(self), ctx, q, *left, below));
                    assert(worth(w, told, s, v));
                    let (table, column) = looked_in(*right)->0;
                    let as_type = taken_within(w.env, *within, settled, table, column);
                    let of = |row: Record| finds(w, as_type, v, column, row);
                    assert(passes_rows(w, test, v, of)) by {
                        assert forall|here: Scope| here.params.contains_pair("v"@, v)
                            implies #[trigger] true_when(w, test, here, of(here.row)) by {
                            assert(true_when(w, test, here, finds(w, as_type, v, column, here.row)));
                        }
                    }
                    let n = many(w, table, of);
                    assert(worth(w, bare, s, Given::Int(n as int)));
                    assert(worth(w, count, s, Given::Int(n as int))) by {
                        assert forall|x: means::Term| #[trigger] says_term(count.formal(), x)
                            implies gives(w, x, s, Given::Int(n as int)) by {
                            lemma_dressed_term(count.formal(), bare.formal(), x);
                        }
                    }
                    lemma_holds_in(q, *expr, depth as nat);
                    lemma_any_found(w, q, *expr, v, of);
                    assert(settled == (right.is is List));
                }
            }
        }
        r
    }

    /// The test of one row: the value, which is passed in as `v`, with what the row
    /// has in the column.
    #[verus_spec(r =>
        ensures
            how.case is None && !how.nocase && !self.search && self.profile.says().language == "yaral"@
                ==> forall|w: World, here: Scope, own: Given|
                #![trigger true_when(w, r, here, finds(w, taken_within(w.env, how.within, how.settled, table@, column@), own, column@, here.row))]
                here.params.contains_pair("v"@, own)
                    ==> true_when(w, r, here, finds(w, taken_within(w.env, how.within, how.settled, table@, column@), own, column@, here.row)),
    )]
    fn row_test(&self, how: Asks, table: &str, column: &str, at: ByteSpan) -> Predicate {
        let Asks {
            within,
            settled,
            nocase,
            case,
        } = how;
        match within {
            Within::Cidr => self.compared_with(Op::Cidr, column, at),
            Within::Regex => self.compared_with(self.found(nocase), column, at),
            Within::Plain => {
                let equal = self.compared_with(Op::Eq(case), column, at);
                if settled {
                    return equal;
                }
                let network = self.compared_with(Op::Cidr, column, at);
                let pattern = self.compared_with(self.found(nocase), column, at);
                proof_decl! { let ghost tests = (equal, network, pattern); }
                // Each column has a type of its own.
                let mut why = self.profile.unknown("column_type");
                let mut id = why.id.clone();
                id.push(':');
                id.push_str(table);
                id.push('.');
                id.push_str(column);
                why.id = id;
                let made = one_of(&why, [equal, network, pattern]);
                let r = made.at(self.session.place(at), self.session.via());
                proof! {
                    if how.case is None && !how.nocase && !self.search && self.profile.says().language == "yaral"@ {
                        reveal_strlit("column_type");
                        reveal_strlit("yaral");
                        reveal_strlit("yaral:column_type:");
                        assert(why.name() =~= column_type(table@, column@));
                        assert forall|w: World, here: Scope, own: Given|
                            #![trigger true_when(w, r, here, finds(w, taken_within(w.env, how.within, how.settled, table@, column@), own, column@, here.row))]
                            here.params.contains_pair("v"@, own)
                                implies true_when(w, r, here, finds(w, taken_within(w.env, how.within, how.settled, table@, column@), own, column@, here.row)) by {
                            let hold = seq![
                                finds(w, Within::Plain, own, column@, here.row),
                                finds(w, Within::Cidr, own, column@, here.row),
                                finds(w, Within::Regex, own, column@, here.row),
                            ];
                            assert(true_when(w, tests.0, here, hold[0]));
                            assert(true_when(w, tests.1, here, hold[1]));
                            assert(true_when(w, tests.2, here, hold[2]));
                            assert(true_when(w, made, here, hold[picked(w.env, why.name(), 3)]));
                            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p)
                                implies tells(w, p, here, hold[picked(w.env, why.name(), 3)]) by {
                                lemma_dressed(r.formal(), made.formal(), p);
                            }
                        }
                    }
                }
                r
            }
        }
    }

    /// The operator that finds a pattern.
    #[verus_spec(r =>
        ensures
            !nocase && !self.search ==> asks(r, Within::Regex),
    )]
    fn found(&self, nocase: bool) -> Op {
        let case = match self.case_of(nocase, None) {
            Some(case) => case,
            None => Choice::of(Case::Exact),
        };
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
        }
        proof! {
            Case::Exact.lemma_reads();
            Dialect::Re2.lemma_reads();
            Span::Part.lemma_reads();
        }
        Op::Regex(case, Dialect::Re2, "", Span::Part)
    }

    /// The value that is passed in, compared with what a row has in a column.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, own: Given, within: Within|
                #![trigger true_when(w, r, here, finds(w, within, own, column@, here.row))]
                asks(op, within) && here.params.contains_pair("v"@, own)
                    ==> true_when(w, r, here, finds(w, within, own, column@, here.row)),
    )]
    fn compared_with(&self, op: Op, column: &str, at: ByteSpan) -> Predicate {
        let given = Term::param("v");
        proof_decl! { let ghost bare_given = given; }
        let given = given.at(self.session.place(at), self.session.via());
        let item = Term::field(column, None);
        proof_decl! { let ghost bare_item = item; }
        let item = item.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost (first, second) = (given, item); }
        let how = How {
            all: false,
            every: None,
            converted: None,
            negated: false,
            missing: Truth::False,
        };
        let values = vec![item];
        proof! { assert(values@ =~= seq![second]); }
        let made = tested(given, op, values, how);
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|w: World, here: Scope, own: Given, within: Within|
                #![trigger true_when(w, r, here, finds(w, within, own, column@, here.row))]
                asks(op, within) && here.params.contains_pair("v"@, own)
                    implies true_when(w, r, here, finds(w, within, own, column@, here.row)) by {
                let u = one(column_of(Given::Map(here.row), column@));
                assert forall|x: means::Term| #[trigger] says_term(first.formal(), x) implies gives(w, x, here, own) by {
                    lemma_dressed_term(first.formal(), bare_given.formal(), x);
                    lemma_param_gives(w, "v"@, here, own);
                }
                assert forall|x: means::Term| #[trigger] says_term(second.formal(), x) implies gives(w, x, here, u) by {
                    lemma_dressed_term(second.formal(), bare_item.formal(), x);
                    lemma_column_gives(w, x, here, column@);
                }
                assert(worth(w, first, here, own));
                assert(worth(w, second, here, u));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, finds(w, within, own, column@, here.row)) by {
                    lemma_dressed(r.formal(), made.formal(), p);
                    let t = p->Test_0;
                    Case::Exact.lemma_reads();
                    Dialect::Re2.lemma_reads();
                    Span::Part.lemma_reads();
                    lemma_made_so_tells(w, p, first, op, seq![second], how, here, own, seq![u]);
                    assert(how == usual());
                    assert(op_says(op, t.op) && case_says(op, t.case));
                }
            }
        }
        r
    }
}

/// How `in` compares.
#[verus_verify]
struct Asks {
    /// What is written before the list.
    within: Within,
    /// Whether that says all: a column of a data table has a type of its own.
    settled: bool,
    /// Whether `nocase` is written.
    nocase: bool,
    /// The letter case of an equality.
    case: Option<Choice<Case>>,
}

/// One of three tests, where the query does not say which.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, hold: Seq<bool>|
            hold.len() == 3 && #[trigger] true_when(w, tests[0], here, hold[0]) && #[trigger] true_when(w, tests[1], here, hold[1])
                && #[trigger] true_when(w, tests[2], here, hold[2])
                ==> true_when(w, r, here, hold[picked(w.env, why.name(), 3)]),
)]
fn one_of(why: &Unknown, tests: [Predicate; 3]) -> Predicate {
    proof_decl! { let ghost all = tests@; }
    let [first, second, third] = tests;
    let of = list(vec![first.json(), second.json(), third.json()]);
    proof_decl! { let ghost listed_tests = json(of); }
    let r = Predicate::from_json(object(vec![
        ("open", of),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ]));
    proof! {
        let written = seq![all[0].formal(), all[1].formal(), all[2].formal()];
        assert(listed_tests->List_0 =~= written);
        assert(r.formal()->Object_0 =~= open_json(*why, listed_tests)->Object_0);
        assert forall|w: World, here: Scope, hold: Seq<bool>|
            hold.len() == 3 && #[trigger] true_when(w, all[0], here, hold[0]) && #[trigger] true_when(w, all[1], here, hold[1])
                && #[trigger] true_when(w, all[2], here, hold[2])
                implies true_when(w, r, here, hold[picked(w.env, why.name(), 3)]) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, hold[picked(w.env, why.name(), 3)]) by {
                lemma_open_all(*why, written, p);
                let ps = p->Open_0.candidates->0;
                assert(says(written[0], ps[0]) && says(written[1], ps[1]) && says(written[2], ps[2]));
                assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], here, hold[i]) by {
                    assert(i == 0 || i == 1 || i == 2);
                }
                lemma_several_tell(w, p, why.name(), here, hold);
            }
        }
    }
    r
}

verus! {

/// The table and the column that `in` looks in.
pub(super) open spec fn looked_in(right: Part) -> Option<(Text, Text)> {
    match right.is {
        Kind::List(name) => Some((name@, "value"@)),
        Kind::Column(table, column) => Some((table@, column@)),
        _ => None,
    }
}

/// Whether [`Lowering::within_list`] is proved of a part: `in` without `nocase`, of
/// a side that a proved comparison has too and whose value is proved, and a list or a
/// column of a data table.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool {
    part.is matches Kind::In(left, _, right, nocase) && {
        &&& !nocase
        &&& simple(part)
        &&& sided(*left) && covered_plain(*left, depth + 1)
        &&& looked_in(*right) is Some
    }
}

/// What `in` needs beside what its left side needs: it is not in a search, whose
/// setting may ignore case; the side has one value; and each row of the list has
/// one, or none.
pub(super) open spec fn list_ready(l: Lowering, q: Asked, part: Part, depth: nat) -> bool {
    part.is matches Kind::In(left, _, right, _) ==> {
        &&& !l.search
        &&& single(meant(q, *left, depth + 1, None))
        &&& looked_in(*right) matches Some((table, column)) ==> forall|i: int|
            0 <= i < (q.env.references)(table).len() ==> single(
                cell(#[trigger] (q.env.references)(table)[i], column),
            )
    }
}

/// How a row is compared: as is written, or for a column whose type the query does
/// not say, as the type that the environment takes ([`column_within`]).
spec fn taken_within(e: Env, within: Within, settled: bool, table: Text, column: Text) -> Within {
    if settled || within != Within::Plain {
        within
    } else if picked(e, column_type(table, column), 3) == 1 {
        Within::Cidr
    } else if picked(e, column_type(table, column), 3) == 2 {
        Within::Regex
    } else {
        Within::Plain
    }
}

/// The operator of one way to compare.
spec fn op_of(within: Within) -> means::Op {
    match within {
        Within::Plain => means::Op::Eq,
        Within::Cidr => means::Op::Cidr,
        Within::Regex => means::Op::Regex(
            means::Choice::Set(Dialect::Re2),
            Seq::empty(),
            means::Choice::Set(Span::Part),
        ),
    }
}

/// Whether an operator compares so, letter case kept.
spec fn asks(op: Op, within: Within) -> bool {
    forall|o: means::Op, case: means::Choice<Case>| #[trigger]
        op_says(op, o) && #[trigger] case_says(op, case) ==> o == op_of(within) && case
            == means::Choice::Set(Case::Exact)
}

/// How the test of a row is put together: what is undecided finds nothing.
spec fn usual() -> How {
    How { all: false, every: None, converted: None, negated: false, missing: Truth::False }
}

/// Whether the test of a row finds a value in what the row has in a column.
spec fn finds(w: World, within: Within, own: Given, column: Text, row: Record) -> bool {
    passes(
        w.env,
        w.module.tokenizers,
        op_of(within),
        Case::Exact,
        usual(),
        own,
        seq![one(column_of(Given::Map(row), column))],
    )
}

/// A field has the row's value under its name.
proof fn lemma_column_gives(w: World, x: means::Term, at: Scope, name: Text)
    requires
        x == means::Term::Field(name, None),
    ensures
        gives(w, x, at, one(column_of(Given::Map(at.row), name))),
{
    reveal(opentide_semantics::meaning::term);
    reveal(gives);
}

/// The test of one value with one cell says what `in` means of them.
proof fn lemma_cell_passes(e: Env, own: Map<Text, Text>, within: Within, v: Given, u: Given)
    requires
        single(v),
        single(u),
        u == one(u),
    ensures
        passes(e, own, op_of(within), Case::Exact, usual(), v, seq![u]) == member(
            within,
            one(v),
            u,
            Case::Exact,
        ),
{
    let values = seq![u];
    lemma_one_is_settled(v);
    lemma_compared_ones(values, Elements::Any);
    assert(against(values) =~= values);
    assert(values[0] == u);
    assert(listed(one(v)) =~= seq![one(v)]);
    assert(listed(one(v))[0] == one(v));
    let said = compare(e, own, asking(op_of(within), Case::Exact, None), one(v), u);
    reveal(compare);
    reveal(on_texts);
    assert(said is True == member(within, one(v), u, Case::Exact));
}

/// The meaning of `in` in a rule: whether the value is among those of the list.
#[verifier::spinoff_prover]
proof fn lemma_holds_in(q: Asked, part: Part, depth: nat)
    requires
        covered(part, depth),
        depth < depth_limit(),
        !q.search,
    ensures
        part.is matches Kind::In(left, within, right, _) && found_among(
            q,
            within,
            one(meant(q, *left, depth + 1, None)),
            right.is,
            Case::Exact,
        ) == Some(holds(q, part, depth)),
{
    hide(simple);
    hide(covered_plain);
    hide(typing);
    hide(found_among);
    if let Kind::In(left, within, right, _) = part.is {
        assert(holds(q, part, depth) == atom(q, part, depth, None)) by {
            reveal_with_fuel(holds, 3);
            reveal_with_fuel(holds_tested, 3);
            assert(eaches(*left) =~= Seq::<Part>::empty());
            assert(eaches_of(part) =~= Seq::<Part>::empty());
        }
        assert(found_among(
            q,
            within,
            one(meant(q, *left, depth + 1, None)),
            right.is,
            Case::Exact,
        ) is Some) by {
            reveal(found_among);
        }
        reveal_with_fuel(atom, 2);
    }
}

/// Some row of the table passes exactly when the value is among those of the list.
proof fn lemma_any_found(w: World, q: Asked, part: Part, v: Given, of: spec_fn(Record) -> bool)
    requires
        q.env == w.env,
        single(v),
        part.is matches Kind::In(_, within, right, _) && (looked_in(*right) matches Some(
            (table, column),
        ) && {
            &&& forall|row: Record| #[trigger]
                of(row) == finds(
                    w,
                    taken_within(w.env, within, right.is is List, table, column),
                    v,
                    column,
                    row,
                )
            &&& forall|i: int|
                0 <= i < (q.env.references)(table).len() ==> single(
                    cell(#[trigger] (q.env.references)(table)[i], column),
                )
        }),
    ensures
        part.is matches Kind::In(_, within, right, _) && (looked_in(*right) matches Some((table, _))
            && found_among(q, within, one(v), right.is, Case::Exact) == Some(
            many(w, table, of) > 0,
        )),
{
    if let Kind::In(_, within, right, _) = part.is {
        let (table, column) = looked_in(*right)->0;
        let as_type = taken_within(w.env, within, right.is is List, table, column);
        assert(right.is is Column ==> as_type == column_within(q, within, table, column));
        let rows = (q.env.references)(table);
        let kept = rows_of(w, table);
        lemma_some_passed(kept, of, kept.len());
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] of(kept[i]) == member(
            as_type,
            one(v),
            cell(rows[i], column),
            Case::Exact,
        ) by {
            assert(kept[i] == stored(rows[i]));
            let u = cell(rows[i], column);
            assert(single(u));
            lemma_one_is_settled(column_of(Given::Map(stored(rows[i])), column));
            lemma_cell_passes(w.env, w.module.tokenizers, as_type, v, u);
        }
        if many(w, table, of) > 0 {
            let i = choose|i: int| 0 <= i < kept.len() && #[trigger] of(kept[i]);
            assert(member(as_type, one(v), cell(rows[i], column), Case::Exact));
        }
        if found_among(q, within, one(v), right.is, Case::Exact) == Some(true) {
            let i = choose|i: int|
                0 <= i < rows.len() && member(
                    as_type,
                    one(v),
                    cell(#[trigger] rows[i], column),
                    Case::Exact,
                );
            assert(of(kept[i]));
        }
    }
}

} // verus!
