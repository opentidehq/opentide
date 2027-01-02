//! `RGX_EXTRACT`: the columns that it adds under the clauses that read them.
//!
//! What is proved: each row gets what `results` says that an extraction takes from it,
//! and keeps the rest.
use opentide_core::ByteSpan;
use opentide_exabeam::statements::{Selected, Shows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, lemma_one_is_settled, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::beside_told::{lemma_choose_between, lemma_none_tells, lemma_written_for_none};
use super::column::Column;
#[cfg(verus_keep_ghost)]
use super::column::{lemma_raw, raw};
#[cfg(verus_keep_ghost)]
use super::extracted_told::*;
#[cfg(verus_keep_ghost)]
use super::given::{How, May, given, knows, lemma_given_dressed, lowers, row_alone, then};
use super::glyphs::{Scalar, skip, starts};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, body, field_of, value_of};
use super::names::{own_name, shows_all};
use super::patterns::{captures, takes};
use super::place::{Lower, unknown};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, asked_names};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Op, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, each, says, says_term};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::many::{lemma_call_gives, lemma_event_box_gives, lemma_is_call};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_text_worth, second, tells, true_when, worth};
use crate::words::{Depends, Elements, OnFailure, Repeats, Truth};

#[verus_verify]
impl Lower<'_, '_> {
    /// The rows with the columns that the extractions of a `SELECT` add.
    #[verus_spec(r =>
        ensures
            forall|how: How, by: Seq<Named>, may: May, k: Known|
                #![trigger given(plan.formal(), how, by, may), knows(*self.shown, k)]
                given(plan.formal(), how, by, may) && knows(*self.shown, k) && lowers(*self, how)
                    && (forall|i: int| 0 <= i < columns@.len() ==> ((#[trigger] columns@[i]).shows matches Shows::Extract(_, written)
                        ==> results::extracts(written@)))
                    && !results::clash(asked_names(results::with_names(k, columns@)), columns@)
                    && !results::has_own_name(asked_names(results::with_names(k, columns@)), columns@)
                    ==> given(r.formal(), how, Seq::empty(), then(may, extracts_to(k, columns@))),
    )]
    pub fn extracted(&self, plan: Plan, columns: &[Selected], at: ByteSpan) -> Plan {
        let star = shows_all(columns);
        let mut set = Vec::new();
        proof_decl! { let ghost mut src = Seq::<int>::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                star == results::shows_all(columns@),
                sets_all(*self, columns@, src, set@, i as int),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            proof! {
                if !(columns@[i as int].shows is Extract) {
                    lemma_sets_none(*self, columns@, src, set@, i as int);
                }
            }
            if let Shows::Extract(field, written) = &columns[i].shows {
                proof_decl! { let ghost mut read: Option<Column> = None; }
                let own = match field {
                    Some(field) => {
                        let column = self.shown.column(field);
                        proof! { read = Some(column); }
                        self.taken(&column, written)
                    }
                    None => self.of_raw_log(written),
                };
                proof_decl! { let ghost first = own; }
                let (name, value) = match &columns[i].alias {
                    Some(alias) => (alias.clone(), self.beside_star(star, alias, own)),
                    None => (own_name('f', i), own),
                };
                proof_decl! { let ghost made = value; }
                let placed = term(self.s, value, at);
                proof! {
                    lemma_sets_column(*self, columns@, i as int, read, first, made, placed);
                    lemma_sets_one(*self, columns@, src, set@, i as int, (name, placed));
                    src = src.push(i as int);
                }
                set.push((name, placed));
            }
            i += 1;
        }
        if set.is_empty() {
            proof_decl! { let ghost node = plan.formal(); }
            proof! {
                assert forall|how: How, by: Seq<Named>, may: May, k: Known|
                    #![trigger given(node, how, by, may), knows(*self.shown, k)]
                    given(node, how, by, may) && knows(*self.shown, k) && lowers(*self, how)
                    implies given(node, how, Seq::empty(), then(may, extracts_to(k, columns@))) by {
                    assert(src.len() == 0);
                    assert forall|j: int| 0 <= j < columns@.len() implies !((#[trigger] columns@[j]).shows is Extract) by {
                        if columns@[j].shows is Extract {
                            assert(src.contains(j));
                        }
                    }
                    lemma_adds_no_column(node, how, by, may, k, columns@);
                }
            }
            return plan;
        }
        proof_decl! { let ghost (input, entries) = (plan.formal(), set@); }
        let mapped = plan.map(set);
        proof_decl! { let ghost node = mapped.formal(); }
        let r = mapped.at(self.s.place(at), self.s.via());
        proof! {
            assert forall|how: How, by: Seq<Named>, may: May, k: Known|
                #![trigger given(input, how, by, may), knows(*self.shown, k)]
                given(input, how, by, may) && knows(*self.shown, k) && lowers(*self, how)
                    && (forall|i: int| 0 <= i < columns@.len() ==> ((#[trigger] columns@[i]).shows matches Shows::Extract(_, written)
                        ==> results::extracts(written@)))
                    && !results::clash(asked_names(results::with_names(k, columns@)), columns@)
                    && !results::has_own_name(asked_names(results::with_names(k, columns@)), columns@)
                implies given(r.formal(), how, Seq::empty(), then(may, extracts_to(k, columns@))) by {
                lemma_widens(*self, k, columns@, src, entries, input, node, how, by, may);
                lemma_given_dressed(r.formal(), node, how, Seq::empty(), then(may, extracts_to(k, columns@)));
            }
        }
        r
    }

    /// The value of a column under the name that `AS` gives it. Where `*` stands beside
    /// it, no page says whether what the row has under that name stays.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, x: Value|
                #![trigger self.on_row(q, w, s), worth(w, own, s, x)]
                self.on_row(q, w, s) && worth(w, own, s, x) ==> exists|y: Value| #[trigger]
                    worth(w, r, s, y) && one(y) == (if star {
                        results::kept_beside(q, name@, one(x))
                    } else {
                        one(x)
                    }),
    )]
    pub fn beside_star(&self, star: bool, name: &str, own: Term) -> Term {
        if star {
            let column = self.shown.column(name);
            let there = column.term();
            let why = unknown("alias_beside_star");
            proof_decl! { let ghost (made_of, read, of) = (own, there, column); }
            let tested = there.again();
            proof_decl! { let ghost asked_of = tested; }
            let test = none_of(tested);
            let value = own.again();
            proof_decl! { let ghost (when, then) = (test, value); }
            let kept = Term::choose(vec![(test, value)], Some(there));
            proof_decl! { let ghost chosen = kept; }
            let r = Term::open(&why, own, kept);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, x: Value|
                    #![trigger self.on_row(q, w, s), worth(w, made_of, s, x)]
                    self.on_row(q, w, s) && worth(w, made_of, s, x) implies exists|y: Value| #[trigger]
                        worth(w, r, s, y) && one(y) == results::kept_beside(q, name@, one(x)) by {
                    assert(of.means() == field_of(q, name@));
                    let held = raw(w.env, of.means(), s.row);
                    lemma_raw(q, of.means());
                    assert(worth(w, read, s, held));
                    let none = one(held) is Missing;
                    assert(worth(w, asked_of, s, held));
                    assert(true_when(w, when, s, none));
                    assert(worth(w, then, s, x));
                    lemma_choose_between(w, when, then, read, chosen, s, none, x, held);
                    let other = if none { x } else { held };
                    let y = if second(w.env, why.name()) { other } else { x };
                    assert forall|z: means::Term| #[trigger] says_term(r.formal(), z) implies gives(w, z, s, y) by {
                        let open = z->Open_0;
                        assert(says_term(made_of.formal(), open.candidates->0[0]));
                        assert(says_term(chosen.formal(), open.candidates->0[1]));
                        lemma_open_term_taken(w, open, s, y);
                    }
                    assert(worth(w, r, s, y));
                }
            }
            r
        } else {
            proof! {
                assert forall|q: Asked, w: World, s: Scope, x: Value|
                    #![trigger self.on_row(q, w, s), worth(w, own, s, x)]
                    self.on_row(q, w, s) && worth(w, own, s, x) implies exists|y: Value| #[trigger]
                        worth(w, own, s, y) && one(y) == one(x) by {}
            }
            own
        }
    }

    /// What an extraction takes from the raw log, which the fields of an event need not
    /// have.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| admits(w.module, w.env) ==> #[trigger] worth(w, r, s, raw_log_takes(w.env, s.row, written@)),
    )]
    fn of_raw_log(&self, written: &str) -> Term {
        let pattern = Scalar::read(written).body;
        let text = Term::text(&pattern);
        proof_decl! { let ghost said = text; }
        let given = vec![Argument::Row, Argument::Of(text)];
        let mut of = Boxed::new("RGX_EXTRACT", Why::Unsupported, given);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked_for = of; }
        let r = Term::boxed(of);
        proof! {
            assert forall|w: World, s: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, s, raw_log_takes(w.env, s.row, written@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, raw_log_takes(w.env, s.row, written@)) by {
                    let call = x->Opaque_0;
                    assert(box_says(asked_for, call));
                    assert(argument_says(asked_for.args@[0], call.args[0]));
                    assert(argument_says(asked_for.args@[1], call.args[1]));
                    lemma_text_worth(w, said, s, body(written@));
                    lemma_event_box_gives(w, call, s, Value::Str(body(written@)));
                }
            }
        }
        r
    }

    /// What an extraction takes from a field: with the pattern that RE2 is given, or
    /// either of two.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| admits(w.module, w.env) ==> #[trigger] worth(w, r, s, field_takes(w.env, written@, value_of(row_alone(w.env, s.row), field.means()))),
    )]
    fn taken(&self, field: &Column, written: &str) -> Term {
        match takes(written) {
            (Some(one), Some(other)) => {
                let why = unknown("regex_backslash");
                let first = self.captured(field, &one);
                let second_one = self.captured(field, &other);
                proof_decl! { let ghost (a, b) = (first, second_one); }
                let r = Term::open(&why, first, second_one);
                proof! {
                    assert forall|w: World, s: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, s, field_takes(w.env, written@, value_of(row_alone(w.env, s.row), field.means()))) by {
                        let u = value_of(row_alone(w.env, s.row), field.means());
                        let v = field_takes(w.env, written@, u);
                        assert(worth(w, a, s, captured_by(w.env, one@, u)));
                        assert(worth(w, b, s, captured_by(w.env, other@, u)));
                        assert forall|z: means::Term| #[trigger] says_term(r.formal(), z) implies gives(w, z, s, v) by {
                            let open = z->Open_0;
                            assert(says_term(a.formal(), open.candidates->0[0]));
                            assert(says_term(b.formal(), open.candidates->0[1]));
                            lemma_open_term_taken(w, open, s, v);
                        }
                    }
                }
                r
            }
            (Some(one), None) | (None, Some(one)) => self.captured(field, &one),
            // `unread` has left such a statement out.
            (None, None) => {
                let r = Term::text("");
                proof! {
                    reveal_strlit("");
                    assert(""@ =~= Seq::<char>::empty());
                    assert forall|w: World, s: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, s, field_takes(w.env, written@, value_of(row_alone(w.env, s.row), field.means()))) by {
                        lemma_text_worth(w, r, s, Seq::empty());
                    }
                }
                r
            }
        }
    }

    /// What one pattern takes from a field: a `(?i)` before it ignores the case.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| admits(w.module, w.env) ==> #[trigger] worth(w, r, s, captured_by(w.env, pattern@, value_of(row_alone(w.env, s.row), field.means()))),
    )]
    fn captured(&self, field: &Column, pattern: &str) -> Term {
        proof! { reveal_strlit("(?i)"); }
        proof_decl! { let ghost written = pattern@; }
        let folds = starts(pattern, "(?i)");
        let pattern = if folds {
            skip(pattern, 4)
        } else {
            pattern.to_owned()
        };
        proof! { assert(cased(written).0 == pattern@); }
        if captures(&pattern) == 0 {
            let r = capture(field, &pattern, folds, 0);
            proof! {
                assert forall|w: World, s: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, s, captured_by(w.env, written, value_of(row_alone(w.env, s.row), field.means()))) by {
                    let u = value_of(row_alone(w.env, s.row), field.means());
                    assert(group_at(w.env, pattern@) == 0);
                    assert(worth(w, r, s, captured_of(pattern@, case_of(folds), 0, u)));
                }
            }
            r
        } else {
            let whole = capture(field, &pattern, folds, 0);
            let group = capture(field, &pattern, folds, 1);
            let why = unknown("extract_group");
            proof_decl! { let ghost (a, b) = (whole, group); }
            let r = Term::open(&why, whole, group);
            proof! {
                assert forall|w: World, s: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, s, captured_by(w.env, written, value_of(row_alone(w.env, s.row), field.means()))) by {
                    let u = value_of(row_alone(w.env, s.row), field.means());
                    let v = captured_by(w.env, written, u);
                    assert(worth(w, a, s, captured_of(pattern@, case_of(folds), 0, u)));
                    assert(worth(w, b, s, captured_of(pattern@, case_of(folds), 1, u)));
                    assert(group_at(w.env, pattern@) == if second(w.env, why.name()) { 1nat } else { 0nat });
                    assert forall|z: means::Term| #[trigger] says_term(r.formal(), z) implies gives(w, z, s, v) by {
                        let open = z->Open_0;
                        assert(says_term(a.formal(), open.candidates->0[0]));
                        assert(says_term(b.formal(), open.candidates->0[1]));
                        lemma_open_term_taken(w, open, s, v);
                    }
                }
            }
            r
        }
    }
}

/// Whether a term has no value: equality of the whole of it with none, which is true
/// where both are.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) ==> true_when(w, r, s, one(v) is Missing),
)]
fn none_of(of: Term) -> Predicate {
    proof_decl! { let ghost tested = of; }
    let none = Term::constant(Constant::Missing);
    proof_decl! { let ghost null = none; }
    let values = vec![none];
    proof_decl! { let ghost given = values@; }
    let first = Predicate::test(of, Op::Eq(None), values, Truth::False);
    proof_decl! { let ghost start = first.formal(); }
    let whole = first.elements(Elements::Whole);
    proof_decl! { let ghost middle = whole.formal(); }
    let r = whole.both_missing(Truth::True);
    proof! {
        assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, tested, s, v) implies true_when(w, r, s, one(v) is Missing) by {
            lemma_constant_worth(w, Constant::Missing, null, s);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, one(v) is Missing) by {
                lemma_written_for_none(start, middle, r.formal(), tested.formal(), each(given), p);
                let t = p->Test_0;
                assert(says_term(tested.formal(), t.test));
                assert(each(given)->List_0[0] == null.formal());
                assert(says_term(null.formal(), t.values[0]));
                lemma_none_tells(w, t, s, v);
            }
        }
    }
    r
}

/// A group of the first match of a pattern in a field, or in each element of a list.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope| admits(w.module, w.env) ==> #[trigger] worth(w, r, s, captured_of(pattern@, case_of(folds), group as nat, value_of(row_alone(w.env, s.row), field.means()))),
)]
fn capture(field: &Column, pattern: &str, folds: bool, group: u32) -> Term {
    let case = if folds { "simple" } else { "exact" };
    let read = field.term();
    proof_decl! { let ghost column_read = read; }
    let args = vec![read];
    proof_decl! { let ghost given = args@; }
    let mut made = Term::call("capture", args);
    proof_decl! { let ghost call = made.formal(); }
    made = made.with("pattern", pattern);
    proof_decl! { let ghost first = made.formal(); }
    made = made.with("dialect", "re2");
    proof_decl! { let ghost second_part = made.formal(); }
    made = made.with("case", case);
    proof_decl! { let ghost third = made.formal(); }
    made = made.with("group", group);
    proof_decl! { let ghost fourth = made.formal(); }
    made = made.with("lists", "each");
    proof! {
        lemma_written(seq![call, first, second_part, third, fourth, made.formal()], given, pattern@, case@, group as int);
        assert forall|w: World, s: Scope| admits(w.module, w.env) implies #[trigger] worth(w, made, s, captured_of(pattern@, case_of(folds), group as nat, value_of(row_alone(w.env, s.row), field.means()))) by {
            let of = field.means();
            let u = raw_read(w.env, s.row, of);
            let v = captured_of(pattern@, case_of(folds), group as nat, value_of(row_alone(w.env, s.row), of));
            assert(worth(w, column_read, s, raw(w.env, of, s.row)));
            lemma_term_reads(w, s, *field, column_read);
            lemma_one_is_settled(u);
            assert(captured_of(pattern@, case_of(folds), group as nat, u) == v);
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(w, x, s, v) by {
                lemma_is_call(made.formal(), "capture"@, given, true, x);
                let f = x->Call_0;
                let xs = x->Call_1;
                lemma_read_capture(made.formal(), pattern@, folds, group as nat, f);
                assert(each(given)->List_0[0] == column_read.formal());
                assert(says_term(column_read.formal(), xs[0]));
                lemma_capture_gives(w.env, pattern@, case_of(folds), group as nat, u);
                lemma_call_gives(w, f, xs, true, s, seq![u], v);
            }
        }
    }
    made
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::super::tests::{having, module};

    fn captures(query: &str) -> Vec<Value> {
        having(&module(query), "call", "capture")
    }

    /// The open values of a module whose name is this.
    fn open(query: &str, name: &str) -> usize {
        having(&module(query), "id", &format!("exabeam:{name}")).len()
    }

    #[test]
    fn a_capture_takes_each_value_and_reads_the_case_flag() {
        for (query, case, pattern) in [
            (r#"SELECT RGX_EXTRACT(user, "a.c") AS x"#, "exact", "a.c"),
            (
                r#"SELECT RGX_EXTRACT(user, "(?i)a.c") AS x"#,
                "simple",
                "a.c",
            ),
        ] {
            let found = captures(query);
            assert_eq!(found.len(), 1, "{query}");
            assert_eq!(found[0]["case"], case, "{query}");
            assert_eq!(found[0]["pattern"], pattern, "{query}");
            assert_eq!(found[0]["lists"], "each", "{query}");
            assert_eq!(found[0]["group"], 0, "{query}");
            assert_eq!(open(query, "extract_group"), 0, "{query}");
        }
    }

    #[test]
    fn a_group_and_a_backslash_leave_two_readings() {
        let query = r#"SELECT RGX_EXTRACT(user, "(a)") AS x"#;
        let groups: Vec<Value> = captures(query).iter().map(|c| c["group"].clone()).collect();
        assert_eq!(groups, [0, 1]);
        assert_eq!(open(query, "extract_group"), 1);
        assert_eq!(open(query, "regex_backslash"), 0);
        let query = r#"SELECT RGX_EXTRACT(user, "a\\.c") AS x"#;
        let patterns: Vec<Value> = captures(query)
            .iter()
            .map(|c| c["pattern"].clone())
            .collect();
        assert_eq!(patterns, [r"a\.c", r"a\\.c"]);
        assert_eq!(open(query, "regex_backslash"), 1);
    }

    /// The fields of an event need not have the raw log.
    #[test]
    fn an_extraction_without_a_field_is_a_box_that_stops_nothing() {
        let query = r#"SELECT RGX_EXTRACT("a") AS x"#;
        let boxes = having(&module(query), "box", "RGX_EXTRACT");
        assert_eq!(boxes.len(), 1);
        assert_eq!(boxes[0]["on_failure"], "missing");
    }

    /// Whether what the row has under the name stays is open, of a name that the
    /// catalogue does not list too; where the row has nothing, the new value counts.
    #[test]
    fn beside_a_star_a_name_is_open_between_the_new_value_and_the_rows_own() {
        for alias in ["host", "part"] {
            let query = format!(r#"SELECT *, RGX_EXTRACT(user, "a") AS {alias}"#);
            assert_eq!(open(&query, "alias_beside_star"), 1, "{query}");
            let tests = having(&module(&query), "elements", "whole");
            assert_eq!(tests.len(), 1, "{query}");
            assert_eq!(tests[0]["test"]["field"], alias, "{query}");
            assert_eq!(tests[0]["both_missing"], true, "{query}");
        }
    }
}
