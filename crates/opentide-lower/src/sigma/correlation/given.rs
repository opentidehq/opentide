//! The columns that a correlation reads of the rows of each rule: its keys, the counted values,
//! which rule a row is of and, over another correlation, when it was.
use opentide_sigma::rule::Word;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value as Means};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Fraction;
use vstd::layout::layout_for_val_is_valid;
#[cfg(verus_keep_ghost)]
use vstd::layout::{layout_of_primitives, layout_of_slices, size_of, spec_size_of_val};

#[cfg(verus_keep_ghost)]
use super::super::correlated::{
    self, alias_from, are_fields, counts_values, entry_from, fields_of, inner, near, resolved,
    under,
};
use super::super::names::Names;
use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::are_once;
#[cfg(verus_keep_ghost)]
use super::is_whole;
#[cfg(verus_keep_ghost)]
use super::says::{all_give_columns, by_column, gives_columns, is_named, nth_column, value_column};
#[cfg(verus_keep_ghost)]
use super::split::rows::{Part, lemma_split_from, lemma_unsplit, several_read, split_from};
use super::split::{by_element, several};
use super::{FIRST, LAST, Not, RULE, Read, TIME, Whole, by, counted, nth, once_each};
use crate::form::{Constant, Op, Plan, Predicate, Term, Value as _, Why, text};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each as each_json, says_plan, says_term, written};
#[cfg(verus_keep_ghost)]
use crate::told::windowed::reads_row;
use crate::words::{Case, Kind, Truth};
#[cfg(verus_keep_ghost)]
use cuts::{key_parts, lemma_given, parts_of, value_parts};
#[cfg(verus_keep_ghost)]
use rows::{
    alike_read, all_there, any_number_read, called, converted_read, field_read, given_right,
    is_settled, is_there, lemma_alike, lemma_all_there, lemma_as_number, lemma_cast, lemma_fields,
    lemma_nested_field, lemma_nested_time, lemma_number, lemma_plain_time, lemma_reads_field,
    lemma_rule_number, lemma_under_settled, means_str, names_set, number_read, readings,
    reads_term, right_at, rule_read, sets_right, time_read, under_row,
};

// The proof: what the columns read, and what the plan with them has.
#[cfg(verus_keep_ghost)]
mod cuts;
#[cfg(verus_keep_ghost)]
pub(super) mod rows;

impl Whole<'_> {
    /// The field of a rule that a name of the correlation is: an alias, or itself. `of` is the
    /// entry that has the name.
    #[verus_spec(r =>
        with
            Ghost(n): Ghost<int>,
        requires
            0 <= n < self.of.rules@.len(),
            self.of.rules@[n] == *rule,
        ensures
            match resolved(rules.said(), *self.of, name.text@, n) {
                Some(field) => r matches Ok(found) && found@ == field,
                None => r is Err,
            },
    )]
    fn field<'n>(
        &'n self,
        rules: &Names<'_>,
        name: &'n Word,
        rule: &Word,
        of: &'static str,
    ) -> Read<&'n str> {
        let aliases = &self.of.aliases;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                aliases@ == self.of.aliases@,
                0 <= n < self.of.rules@.len(),
                self.of.rules@[n] == *rule,
                i <= aliases@.len(),
                alias_from(aliases@, name.text@, 0) == alias_from(aliases@, name.text@, i as nat),
            decreases aliases@.len() - i,
        ))]
        while i < aliases.len() {
            if aliases[i].name.text == name.text {
                return match entry(rules, &aliases[i].fields, &rule.text) {
                    Some(field) => named(field, "correlation.aliases"),
                    // One of the entries can have the other name of a rule that nobody supplied.
                    None if rules.find(&rule.text).is_none()
                        && has_unknown(rules, &aliases[i].fields) =>
                    {
                        Err(Not("correlation.aliases", Why::Unresolved))
                    }
                    None => named(&name.text, of),
                };
            }
            i += 1;
        }
        named(&name.text, of)
    }

    /// The field in the rows of a rule. Those of a correlation have its keys, and those of one that
    /// counts may have the event's own fields too, which is open. `of` is the entry that has the
    /// name.
    #[verus_spec(r =>
        with
            Ghost(n): Ghost<int>,
        requires
            0 <= n < self.of.rules@.len(),
            self.of.rules@[n] == *rule,
        ensures
            r is Ok <==> is_there(rules.said(), *self.of, *name, n),
            r matches Ok(x) ==> forall|w: World|
                #[trigger] reads_term(w, x, under_row(w.env, rules.said(), *self.of, *name, n)),
    )]
    fn column(&self, rules: &Names<'_>, name: &Word, rule: &Word, of: &'static str) -> Read<Term> {
        proof_with!(Ghost(n));
        let field = self.field(rules, name, rule, of)?;
        proof_decl! { let ghost said = rules.said(); }
        let Some(inner) = rules.correlation(rule) else {
            let r = Term::field(field, None);
            proof! { lemma_reads_field(said, *self.of, *name, n, field@, field@, r); }
            return Ok(r);
        };
        if is_key(&inner.group_by, field) {
            let key = by(field);
            let r = Term::field(&key, None);
            proof! { lemma_reads_field(said, *self.of, *name, n, field@, key@, r); }
            return Ok(r);
        }
        match &inner.kind {
            Some(kind) if !looks_near(&kind.text) => {
                // Besides its keys, what a correlation that counts has is left to the product.
                let why = unknown("nested_fields");
                let here = Term::field(field, None);
                let nothing = Term::constant(Constant::Missing);
                proof_decl! { let ghost (one, other) = (here.formal(), nothing.formal()); }
                let r = Term::open(&why, here, nothing);
                proof! {
                    assert forall|w: World| #[trigger]
                        reads_term(w, r, under_row(w.env, said, *self.of, *name, n)) by {
                        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies reads_row(
                            w,
                            x,
                            under_row(w.env, said, *self.of, *name, n),
                        ) by {
                            lemma_nested_field(
                                w,
                                said,
                                *self.of,
                                *name,
                                n,
                                field@,
                                why,
                                one,
                                other,
                                x,
                            );
                        }
                    }
                }
                Ok(r)
            }
            _ => Err(Not(of, Why::Unsupported)),
        }
    }

    /// When a row of a rule was, in a correlation that another one is a rule of.
    #[verus_spec(r =>
        with
            Ghost(n): Ghost<int>,
        requires
            0 <= n < self.of.rules@.len(),
            self.of.rules@[n] == *rule,
        ensures
            forall|w: World|
                #[trigger] reads_term(w, r, time_read(w.env, rules.said(), *self.of, n)),
    )]
    fn when_of(&self, rules: &Names<'_>, rule: &Word) -> Term {
        proof_decl! { let ghost (said, of) = (rules.said(), *self.of); }
        if rules.is_correlation(rule) {
            let why = unknown("nested_time");
            let last = Term::field(LAST, None);
            let first = Term::field(FIRST, None);
            proof_decl! { let ghost (one, other) = (last.formal(), first.formal()); }
            let r = Term::open(&why, last, first);
            proof! {
                assert forall|w: World| #[trigger]
                    reads_term(w, r, time_read(w.env, said, of, n)) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies reads_row(
                        w,
                        x,
                        time_read(w.env, said, of, n),
                    ) by {
                        lemma_nested_time(w, said, of, n, why, one, other, x);
                    }
                }
            }
            r
        } else {
            let r = Term::field("$time", None);
            proof! {
                assert forall|w: World| #[trigger]
                    reads_term(w, r, time_read(w.env, said, of, n)) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies reads_row(
                        w,
                        x,
                        time_read(w.env, said, of, n),
                    ) by {
                        lemma_plain_time(w, said, of, n, x);
                    }
                }
            }
            r
        }
    }

    /// The columns that the rows of one rule are given.
    #[verus_spec(r =>
        with
            Ghost(n): Ghost<int>,
        requires
            is_whole(*self, rules.said()),
            0 <= n < self.of.rules@.len(),
            self.of.rules@[n] == *rule,
            place == n,
        ensures
            r is Ok <==> all_there(rules.said(), *self.of, keys@, n) && all_there(
                rules.said(),
                *self.of,
                fields@,
                n,
            ),
            r matches Ok(set) ==> sets_right(rules.said(), *self.of, keys@, fields@, n, set@),
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn columns(
        &self,
        rules: &Names<'_>,
        keys: &[&Word],
        fields: &[&Word],
        rule: &Word,
        place: i64,
    ) -> Read<Vec<(String, Term)>> {
        proof_decl! {
            let ghost (said, of) = (rules.said(), *self.of);
            let ghost kind = of.kind->0.text@;
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                is_whole(*self, said),
                said == rules.said(),
                of == *self.of,
                0 <= n < of.rules@.len(),
                of.rules@[n] == *rule,
                i <= keys@.len(),
                set@.len() == i,
                forall|k: int| 0 <= k < i ==> is_there(said, of, *#[trigger] keys@[k], n),
                forall|k: int|
                    0 <= k < i ==> right_at(said, of, keys@, fields@, n, k, #[trigger] set@[k]),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let key = keys[i];
            proof_with!(Ghost(n));
            let found = self.column(rules, key, rule, "correlation.group-by");
            let of_key = match found {
                Ok(x) => x,
                Err(why) => {
                    proof! { assert(!is_there(said, of, *keys@[i as int], n)); }
                    return Err(why);
                }
            };
            let name = by(&key.text);
            let alone = value(&of_key);
            let read = several(&of_key, alone);
            proof! {
                assert forall|w: World| #[trigger]
                    reads_term(w, read, readings(w.env, said, of, keys@, fields@, n)[i as int]) by {
                    assert(reads_term(w, of_key, under_row(w.env, said, of, *key, n)));
                    assert(reads_term(w, alone, alike_read(w.env, under_row(w.env, said, of, *key, n))));
                    assert(readings(w.env, said, of, keys@, fields@, n)[i as int] == several_read(
                        w.env,
                        under_row(w.env, said, of, *key, n),
                    ));
                }
                assert(names_set(said, of, keys@, fields@)[i as int] == by_column(key.text@));
            }
            set.push((name, read));
            i += 1;
        }
        let as_value = self.kind == "value_count";
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                is_whole(*self, said),
                said == rules.said(),
                of == *self.of,
                kind == of.kind->0.text@,
                as_value == (kind == "value_count"@),
                0 <= n < of.rules@.len(),
                of.rules@[n] == *rule,
                j <= fields@.len(),
                set@.len() == keys@.len() + j,
                forall|k: int| 0 <= k < keys@.len() ==> is_there(said, of, *#[trigger] keys@[k], n),
                forall|k: int| 0 <= k < j ==> is_there(said, of, *#[trigger] fields@[k], n),
                forall|k: int|
                    0 <= k < set@.len() ==> right_at(
                        said,
                        of,
                        keys@,
                        fields@,
                        n,
                        k,
                        #[trigger] set@[k],
                    ),
            decreases fields@.len() - j,
        ))]
        while j < fields.len() {
            let field = fields[j];
            proof_with!(Ghost(n));
            let found = self.column(rules, field, rule, "correlation.condition.field");
            let of_field = match found {
                Ok(x) => x,
                Err(why) => {
                    proof! { assert(!is_there(said, of, *fields@[j as int], n)); }
                    return Err(why);
                }
            };
            let read = if as_value {
                several(&of_field, value(&of_field))
            } else {
                number(&of_field)
            };
            let name = counted(&field.text);
            proof_decl! { let ghost at = keys@.len() + j as int; }
            proof! {
                assert forall|w: World| #[trigger]
                    reads_term(w, read, readings(w.env, said, of, keys@, fields@, n)[at]) by {
                    let under = under_row(w.env, said, of, *field, n);
                    assert(reads_term(w, of_field, under));
                    lemma_under_settled(w.env, said, of, *field, n);
                    assert(readings(w.env, said, of, keys@, fields@, n)[at] == field_read(
                        w.env,
                        of,
                        under,
                    ));
                }
                assert(names_set(said, of, keys@, fields@)[at] == value_column(field.text@));
            }
            set.push((name, read));
            j += 1;
        }
        proof_decl! { let ghost at = (keys@.len() + fields@.len()) as int; }
        let temporal = looks_near(self.kind);
        if temporal {
            let read = Term::constant(Constant::Int(place));
            proof! {
                assert forall|w: World| #[trigger]
                    reads_term(w, read, readings(w.env, said, of, keys@, fields@, n)[at]) by {
                    assert(readings(w.env, said, of, keys@, fields@, n)[at] == rule_read(n));
                    assert forall|x: means::Term| #[trigger] says_term(read.formal(), x) implies reads_row(
                        w,
                        x,
                        rule_read(n),
                    ) by {
                        lemma_rule_number(w, n, place, x);
                    }
                }
                assert(names_set(said, of, keys@, fields@)[at] == "sigma::rule"@);
            }
            set.push((RULE.to_owned(), read));
        }
        if self.nested {
            proof_with!(Ghost(n));
            let read = self.when_of(rules, rule);
            proof_decl! { let ghost last = set@.len() as int; }
            proof! {
                assert forall|w: World| #[trigger]
                    reads_term(w, read, readings(w.env, said, of, keys@, fields@, n)[last]) by {
                    assert(reads_term(w, read, time_read(w.env, said, of, n)));
                    assert(readings(w.env, said, of, keys@, fields@, n)[last] == time_read(
                        w.env,
                        said,
                        of,
                        n,
                    ));
                }
                assert(names_set(said, of, keys@, fields@)[last] == "sigma::time"@);
            }
            set.push((TIME.to_owned(), read));
        }
        Ok(set)
    }

    /// The rows of each rule with the columns that this correlation reads.
    #[verus_spec(r =>
        requires
            is_whole(*self, rules.said()),
            inputs@.len() == self.of.rules@.len(),
        ensures
            r matches Ok(made) ==> all_give_columns(rules.said(), *self.of, inputs@, made@),
            r is Ok <==> are_fields(rules.said(), *self.of, self.of.group_by@) && are_fields(
                rules.said(),
                *self.of,
                fields_of(*self.of),
            ),
    )]
    pub(super) fn inputs(&self, rules: &Names<'_>, inputs: Vec<Plan>) -> Read<Vec<Plan>> {
        let of = self.of;
        let keys = self.keys();
        let fields = once_each(self.fields());
        proof_decl! {
            let ghost said = rules.said();
            let ghost given = inputs@;
        }
        let mut made: Vec<Plan> = Vec::with_capacity(inputs.len());
        let mut places: Vec<usize> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == given,
                is_whole(*self, said),
                said == rules.said(),
                of == self.of,
                given.len() == of.rules@.len(),
                are_once(keys@, of.group_by@),
                are_once(fields@, fields_of(*of)),
                made@.len() == iter.index(),
                places@.len() == iter.index(),
                forall|m: int|
                    0 <= m < made@.len() ==> #[trigger] all_there(said, *of, keys@, m),
                forall|m: int|
                    0 <= m < made@.len() ==> #[trigger] all_there(said, *of, fields@, m),
                forall|m: int|
                    0 <= m < made@.len() ==> given_right(
                        said,
                        *of,
                        given[m].formal(),
                        (#[trigger] made@[m]).formal(),
                        m,
                    ),
        ))]
        for plan in inputs {
            proof_decl! { let ghost n = iter.index() as int; }
            let at = places.len();
            places.push(at);
            let place = last_place(&places);
            let rule = &of.rules[at];
            proof_with!(Ghost(n));
            let columns = self.columns(rules, &keys, &fields, rule, place);
            let set = match columns {
                Ok(set) => set,
                Err(why) => {
                    proof! {
                        lemma_all_there(said, *of, keys@, of.group_by@, n);
                        lemma_all_there(said, *of, fields@, fields_of(*of), n);
                    }
                    return Err(why);
                }
            };
            proof_decl! {
                let ghost from = plan.formal();
                let ghost sets = set@;
            }
            let with = if set.is_empty() { plan } else { plan.map(set) };
            proof_decl! { let ghost mid = with.formal(); }
            let next = each_element(with, &keys, &fields, self.kind == "value_count");
            proof! {
                assert((self.kind@ == "value_count"@) == counts_values(*of));
                lemma_given(said, *of, keys@, fields@, n, from, mid, next.formal(), sets);
            }
            made.push(next);
        }
        proof! {
            lemma_fields(said, *of, keys@, of.group_by@);
            lemma_fields(said, *of, fields@, fields_of(*of));
            assert forall|m: int, p: means::Plan|
                0 <= m < made@.len() && #[trigger] says_plan(made@[m].formal(), p) implies exists|
                q: means::Plan,
            |
                #[trigger] says_plan(given[m].formal(), q) && gives_columns(said, *of, m, q, p) by {
                assert(given_right(said, *of, given[m].formal(), made@[m].formal(), m));
            }
        }
        Ok(made)
    }
}

/// A row for each element of the keys and, where they are counted as values, of the fields.
#[verus_spec(r =>
    ensures
        split_from(plan.formal(), r.formal(), parts_of(keys@, fields@, as_value)),
)]
fn each_element(plan: Plan, keys: &[&Word], fields: &[&Word], as_value: bool) -> Plan {
    proof_decl! { let ghost from = plan.formal(); }
    proof! {
        lemma_unsplit(from);
        assert(key_parts(keys@.take(0)) =~= Seq::empty());
    }
    let mut next = plan;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            split_from(from, next.formal(), key_parts(keys@.take(i as int))),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        proof_decl! { let ghost before = next.formal(); }
        next = by_element(next, &by(&keys[i].text), None);
        proof! {
            let part = Part { column: by_column(keys@[i as int].text@), index: None };
            let parts = key_parts(keys@.take(i as int));
            lemma_split_from(from, before, next.formal(), parts, part);
            assert(parts.push(part) =~= key_parts(keys@.take(i + 1)));
        }
        i += 1;
    }
    proof! { assert(keys@.take(keys@.len() as int) =~= keys@); }
    if !as_value {
        proof! { assert(parts_of(keys@, fields@, false) =~= key_parts(keys@)); }
        return next;
    }
    proof! {
        assert(key_parts(keys@) + value_parts(fields@.take(0)) =~= key_parts(keys@));
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= fields@.len(),
            split_from(
                from,
                next.formal(),
                key_parts(keys@) + value_parts(fields@.take(j as int)),
            ),
        decreases fields@.len() - j,
    ))]
    while j < fields.len() {
        proof_decl! { let ghost before = next.formal(); }
        let field = &fields[j].text;
        next = by_element(next, &counted(field), Some(&nth(field)));
        proof! {
            let part = Part { column: value_column(field@), index: Some(nth_column(field@)) };
            let parts = key_parts(keys@) + value_parts(fields@.take(j as int));
            lemma_split_from(from, before, next.formal(), parts, part);
            assert(parts.push(part) =~= key_parts(keys@) + value_parts(fields@.take(j + 1)));
        }
        j += 1;
    }
    proof! { assert(fields@.take(fields@.len() as int) =~= fields@); }
    next
}

/// A field, where it has a name. `of` is the entry that says it.
#[verus_spec(r =>
    ensures
        r is Ok <==> field@.len() > 0,
        r matches Ok(found) ==> found@ == field@,
)]
fn named<'n>(field: &'n str, of: &'static str) -> Read<&'n str> {
    if field.is_empty() {
        return Err(Not(of, Why::Unresolved));
    }
    Ok(field)
}

/// The field of the first of an alias' entries that is for a rule.
#[verus_spec(r =>
    ensures
        match entry_from(rules.said(), fields@, rule@, 0) {
            Some(field) => r matches Some(found) && found@ == field,
            None => r is None,
        },
)]
fn entry<'a>(rules: &Names<'_>, fields: &'a [(Word, Word)], rule: &str) -> Option<&'a str> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            entry_from(rules.said(), fields@, rule@, 0) == entry_from(
                rules.said(),
                fields@,
                rule@,
                i as nat,
            ),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        if rules.same(&fields[i].0.text, rule) {
            return Some(&fields[i].1.text);
        }
        i += 1;
    }
    None
}

/// Whether one of an alias' entries is for a rule that nobody supplied.
#[verus_spec(r =>
    ensures
        r == correlated::has_unknown(rules.said(), fields@),
)]
fn has_unknown(rules: &Names<'_>, fields: &[(Word, Word)]) -> bool {
    proof! { reveal(correlated::has_unknown); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            forall|j: int|
                0 <= j < i ==> (rules.said().find)((#[trigger] fields@[j]).0.text@) is Some,
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        if rules.find(&fields[i].0.text).is_none() {
            proof! {
                reveal(correlated::has_unknown);
                assert((rules.said().find)(fields@[i as int].0.text@) is None);
            }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name is one of some words.
#[verus_spec(r =>
    ensures
        r == is_named(words@, name@),
)]
fn is_key(words: &[Word], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= words@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] words@[k]).text@ != name@,
        decreases words@.len() - i,
    ))]
    while i < words.len() {
        if words[i].text.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a type is one of those that look for events near each other.
#[verus_spec(r =>
    ensures
        r == near(kind@),
)]
fn looks_near(kind: &str) -> bool {
    kind == "temporal" || kind == "temporal_ordered"
}

/// A value read as a number, also a text: a whole one where it is that, so that a large one keeps every digit.
#[verus_spec(r =>
    ensures
        forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) ==> reads_term(w, r, any_number_read(says)),
)]
fn any_number(of: &Term) -> Term {
    let to_int = vec![("to", Kind::Int.json()), ("fraction", text("missing"))];
    let to_real = vec![("to", Kind::Real.json())];
    proof_decl! { let ghost (first, second) = (written(to_int@), written(to_real@)); }
    let first_of = vec![of.again()];
    let second_of = vec![of.again()];
    proof_decl! { let ghost (a, b) = (first_of@, second_of@); }
    let whole = Term::call_with("cast", first_of, to_int);
    let decimal = Term::call_with("cast", second_of, to_real);
    let both = vec![whole, decimal];
    proof_decl! { let ghost all = both@; }
    let r = Term::call("coalesce", both);
    proof! {
        assert(first =~= seq![("to"@, Kind::Int.formal()), ("fraction"@, formal::Json::Str("missing"@))]);
        assert(second =~= seq![("to"@, Kind::Real.formal())]);
        assert(each_json(a)->List_0 =~= seq![of.formal()]);
        assert(each_json(b)->List_0 =~= seq![of.formal()]);
        assert(each_json(all)->List_0 =~= seq![all[0].formal(), all[1].formal()]);
        assert forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) implies reads_term(w, r, any_number_read(says)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies reads_row(
                w,
                x,
                any_number_read(says),
            ) by {
                assert(all[0].formal() == called("cast"@, each_json(a), first));
                assert(all[1].formal() == called("cast"@, each_json(b), second));
                lemma_number(w, of.formal(), all[0].formal(), all[1].formal(), says, x);
            }
        }
    }
    r
}

/// A value as a number, where the product reads it as one: a text is one, or numbers are alone.
#[verus_spec(r =>
    ensures
        forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) && is_settled(says) ==> reads_term(w, r, number_read(w.env, says)),
)]
fn number(of: &Term) -> Term {
    let why = unknown("conversion");
    let (one, other) = (vec![of.again()], vec![of.again()]);
    proof_decl! { let ghost (a, b) = (one@[0], other@[0]); }
    proof! { assert(one@ =~= seq![a] && other@ =~= seq![b]); }
    let (beside, alone) = (Term::call("type_of", one), Term::call("type_of", other));
    let texts = vec![Term::text("int"), Term::text("real"), Term::text("string")];
    let numbers = vec![Term::text("int"), Term::text("real")];
    proof_decl! { let ghost (kinds, words) = ((beside, alone), (texts@, numbers@)); }
    // To add a value up is to read it beside other numbers, where a yes or no is a text.
    let ways = vec![
        Predicate::literal(Truth::True),
        test(beside, Op::Eq(None), texts),
        test(alone, Op::Eq(None), numbers),
    ];
    proof_decl! { let ghost ways_are = ways@; }
    let is_one = Predicate::one_of(&why, ways);
    let read = any_number(of);
    let cases = vec![(is_one, read)];
    proof! { assert(cases@ =~= seq![(is_one, read)]); }
    let r = Term::choose(cases, None);
    proof! {
        assert forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) && is_settled(says) implies reads_term(w, r, number_read(w.env, says)) by {
            assert(reads_term(w, a, says) && reads_term(w, b, says));
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies reads_row(
                w,
                x,
                number_read(w.env, says),
            ) by {
                lemma_as_number(w, is_one, why, kinds, (a, b), words, ways_are, read, says, x);
            }
        }
    }
    r
}

/// A value that is compared as a key.
#[verus_spec(r =>
    ensures
        forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) ==> reads_term(w, r, alike_read(w.env, says)),
)]
fn value(of: &Term) -> Term {
    let first = as_text(of);
    let second = as_text(of);
    let to_lower = vec![("case", Case::Ascii.json())];
    proof_decl! { let ghost options = written(to_lower@); }
    let inner = vec![second];
    proof_decl! { let ghost args = inner@; }
    let lower = Term::call_with("lower", inner, to_lower);
    let why = unknown("key_case");
    proof_decl! { let ghost (one, other) = (first.formal(), lower.formal()); }
    let r = Term::open(&why, first, lower);
    proof! {
        assert(options =~= seq![("case"@, Case::Ascii.formal())]);
        assert(each_json(args)->List_0 =~= seq![args[0].formal()]);
        assert forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) implies reads_term(w, r, alike_read(w.env, says)) by {
            assert(reads_term(w, first, converted_read(says, means_str(), Fraction::Cut)));
            assert(reads_term(w, second, converted_read(says, means_str(), Fraction::Cut)));
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies reads_row(
                w,
                x,
                alike_read(w.env, says),
            ) by {
                lemma_alike(w, why, one, args[0].formal(), other, says, x);
            }
        }
    }
    r
}

/// A value as a text.
#[verus_spec(r =>
    ensures
        forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) ==> reads_term(
                w,
                r,
                converted_read(says, means_str(), Fraction::Cut),
            ),
)]
fn as_text(of: &Term) -> Term {
    let to = vec![("to", Kind::Str.json())];
    proof_decl! { let ghost options = written(to@); }
    let args = vec![of.again()];
    proof_decl! { let ghost all = args@; }
    let r = Term::call_with("cast", args, to);
    proof! {
        assert(options =~= seq![("to"@, Kind::Str.formal())]);
        assert(each_json(all)->List_0 =~= seq![of.formal()]);
        assert forall|w: World, says: spec_fn(Record) -> Means|
            #[trigger] reads_term(w, *of, says) implies reads_term(
            w,
            r,
            converted_read(says, means_str(), Fraction::Cut),
        ) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies reads_row(
                w,
                x,
                converted_read(says, means_str(), Fraction::Cut),
            ) by {
                lemma_cast(w, of.formal(), options, Kind::Str, Fraction::Cut, says, x);
            }
        }
    }
    r
}

verus! {

/// The place of the last of some counted rules, as a whole number of a module. No list is longer
/// than the largest such number.
fn last_place(counted: &Vec<usize>) -> (r: i64)
    requires
        counted@.len() > 0,
    ensures
        r == counted@.len() - 1,
{
    // A list takes no more bytes than the largest `isize`, which is what bounds its length.
    #[cfg_attr(not(verus_keep_ghost), expect(unused_variables, reason = "only the proof reads it"))]
    let all: &[usize] = counted.as_slice();
    layout_for_val_is_valid::<[usize]>(Tracked(all));
    proof {
        broadcast use {layout_of_slices, layout_of_primitives};

        let (len, size) = (all@.len() as int, size_of::<usize>() as int);
        assert(spec_size_of_val::<[usize]>(all) == len * size);
        assert(size >= 1);
        assert(len <= len * size) by (nonlinear_arith)
            requires
                size >= 1,
                len >= 0,
        ;
        assert(len <= isize::MAX);
    }
    i64::try_from(counted.len() - 1).unwrap_or(i64::MAX)
}

} // verus!
