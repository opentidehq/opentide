//! `parseCsv()` as a stage: the filter on the field, and the `map` that sets the columns.
//! The term of one column's value is stated and not proved ([`Lowerer::csv_value`]).
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::asks::true_there;
use super::super::super::filter::RAW;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{can_set, lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::csv_stage::{csv_column_value, csv_fields, csv_to, lemma_csv_stage};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields::fields_of;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields_set::{each_of, lemma_sets_as, writes};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::filters::lemma_coalesce;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::{lemma_as_worth, or_else};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sound;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    self, Says, Shape, alike, asked, event_of, fit, holds_field, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::given::lemma_argument;
#[cfg(verus_keep_ghost)]
use super::super::super::kv_value::held;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, args_of, argument, field, open_name, unticked};
use super::super::super::names::chars_of;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::{csv_args, csv_gives, csv_means, each_zero_or_one};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{name_in, names_given, spelled, switch};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::filters::passing;
use super::super::super::{Columns, Flow, Lowerer};
use super::super::Field;
use super::super::boxes::settable;
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::written::{given, names_written, switched, text_written};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, says as says_predicate};
use crate::placed::{put, term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_literal_tells, lemma_open_tells, lemma_present_tells, second, tells, true_when, worth,
};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};

verus! {

/// The most columns a `parseCsv()` names.
const COLUMNS: usize = 64;

spec fn text_worth(w: World, at: Scope, text: Term, of: Option<Text>) -> bool {
    worth(w, text, at, held(of))
}

/// Whether a term is the text of the field that is read, wherever it is seen.
spec fn text_is(
    names: crate::told::plans::Names,
    query: Text,
    cols: crate::cql::meaning::Layout,
    text: Term,
    from: Text,
) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        (Place { query, cols }).sees(q, w, s) ==> text_worth(
            w,
            s,
            text,
            formal::as_text(field(q, from)),
        )
}

/// A value as a text is what is read as its text.
proof fn lemma_text_of(v: Value)
    ensures
        opentide_semantics::number::cast(
            v,
            opentide_semantics::words::Kind::Str,
            None,
            opentide_semantics::words::Fraction::Cut,
        ) == held(formal::as_text(v)),
{
    crate::cql::flow::sort_terms::lemma_one_one(v);
}

/// What one column gets.
spec fn value_says(from: Text, k: int, delimiter: char, trim: bool, exclude_empty: bool) -> Says {
    |q: Asked|
        csv_column_value(q.env, formal::as_text(field(q, from)), k, delimiter, trim, exclude_empty)
}

/// What a column holds behind the stage: what it gets, or what it had.
spec fn column_says(
    from: Text,
    column: Text,
    k: int,
    delimiter: char,
    trim: bool,
    exclude_empty: bool,
) -> Says {
    |q: Asked| or_else(value_says(from, k, delimiter, trim, exclude_empty)(q), field(q, column))
}

/// The `map` that sets the columns is what [`csv_to`] says.
proof fn lemma_writes(
    names: crate::told::plans::Names,
    s: Shape,
    from: Text,
    columns: Seq<Text>,
    delimiter: char,
    trim: bool,
    exclude_empty: bool,
    says: spec_fn(int) -> Says,
)
    requires
        from.len() > 0,
        forall|k: int| 0 <= k < columns.len() ==> (#[trigger] columns[k]).len() > 0,
        forall|k: int|
            0 <= k < columns.len() ==> #[trigger] says(k) == column_says(
                from,
                columns[k],
                k,
                delimiter,
                trim,
                exclude_empty,
            ),
    ensures
        flow::puts::sets_as(
            names,
            s,
            csv_fields(columns),
            each_of(says, columns.len()),
            made_by(csv_to(from, columns, delimiter, exclude_empty, trim)),
        ),
{
    let to = csv_to(from, columns, delimiter, exclude_empty, trim);
    let fields = csv_fields(columns);
    assert(fields.len() == columns.len());
    assert(writes(names, s, fields, says, to)) by {
        assert forall|w: World, row: Record|
            #![trigger has_plans(w, names), fit(ground(w), s, row)]
            has_plans(w, names) && fit(ground(w), s, row) implies {
            let had = event_of(ground(w), s.query, s.cols, row);
            alike(
                to(ground(w), had),
                super::super::super::flow::layouts::with_all(
                    had,
                    fields,
                    each_of(says, fields.len())(asked(ground(w), s.query, s.cols, row)),
                ),
            )
        } by {
            let q = asked(ground(w), s.query, s.cols, row);
            let had = event_of(ground(w), s.query, s.cols, row);
            assert(had(from) == field(q, from));
            assert(q.env == ground(w).env);
            let a = Seq::new(
                columns.len(),
                |k: int|
                    or_else(
                        csv_column_value(
                            ground(w).env,
                            formal::as_text(had(from)),
                            k,
                            delimiter,
                            trim,
                            exclude_empty,
                        ),
                        had(columns[k]),
                    ),
            );
            let b = each_of(says, fields.len())(q);
            assert forall|k: int| 0 <= k < columns.len() implies a[k] == b[k] by {
                assert(columns[k].len() > 0);
                assert(had(columns[k]) == field(q, columns[k]));
                assert(says(k) == column_says(from, columns[k], k, delimiter, trim, exclude_empty));
            }
            assert(a =~= b);
        }
    }
    lemma_sets_as(names, s, fields, says, to);
}

/// A column that gets a value, or keeps its own, holds what a field holds.
proof fn lemma_column_holds(
    names: crate::told::plans::Names,
    query: Text,
    cols: crate::cql::meaning::Layout,
    column: Text,
    new_says: Says,
    is: Says,
)
    requires
        column.len() > 0,
        forall|g: Ground| #[trigger] (names.given)(g) ==> flow::vendors(g),
        holds_field(names, query, cols, new_says, false),
        forall|q: Asked| #[trigger] is(q) == or_else(new_says(q), field(q, column)),
    ensures
        holds_field(names, query, cols, is, false),
{
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = is(asked(ground(w), query, cols, row));
        settled(v) && one_string(v)
    } by {
        let q = asked(ground(w), query, cols, row);
        let new = new_says(q);
        assert(settled(new) && one_string(new));
        lemma_field_settled(ground(w), query, cols, row, column);
        assert(is(q) == or_else(new, field(q, column)));
    }
}

} // verus!

/// The field, the columns, the delimiter, `excludeEmpty` and `trim` of a `parseCsv()`
/// whose arguments are written out.
#[verus_spec(r =>
    ensures
        r matches Some((from, columns, delimiter, exclude_empty, trim)) ==> csv_args(*call) == Some(
            (from@, columns@.map_values(|c: String| c@), delimiter, exclude_empty, trim),
        ) && from@.len() > 0,
)]
fn csv_asked(call: &Call) -> Option<(String, Vec<String>, char, bool, bool)> {
    let only = ["columns", "delimiter", "excludeEmpty", "field", "trim"];
    if !call.only(&only) {
        return None;
    }
    proof! {
        reveal_strlit("field");
        reveal_strlit("columns");
        reveal_strlit("delimiter");
        reveal_strlit("excludeEmpty");
        reveal_strlit("trim");
        reveal_strlit("@rawstring");
    }
    let from = match given(call, "field") {
        None => RAW.to_owned(),
        Some(arg) => {
            let text = text_written(arg)?;
            let chars = chars_of(text.as_str());
            if chars.is_empty() || chars[0] == '`' {
                return None;
            }
            text.clone()
        }
    };
    let delimiter = match given(call, "delimiter") {
        None => ',',
        Some(arg) => {
            let chars = chars_of(text_written(arg)?.as_str());
            if chars.len() != 1 {
                return None;
            }
            chars[0]
        }
    };
    let exclude_empty = switched(call, "excludeEmpty", false)?;
    let trim = switched(call, "trim", false)?;
    let columns = names_written(call, "columns")?;
    if columns.is_empty() || columns.len() > COLUMNS || delimiter == '"' || !distinct(&columns) {
        return None;
    }
    proof! {
        let args = args_of(*call);
        let all = seq!["columns"@, "delimiter"@, "excludeEmpty"@, "field"@, "trim"@];
        assert forall|i: int| 0 <= i < args.len() implies all.contains((#[trigger] args[i]).0) by {
            assert(args[i].0 == call.args@[i].0@);
            let k = choose|k: int| 0 <= k < only@.len() && (#[trigger] only@[k])@ == call.args@[i].0@;
            assert(all[k] == only@[k]@);
        }
        assert forall|i: int, j: int|
            #![trigger args[i], args[j]]
            0 <= i < args.len() && 0 <= j < args.len() && args[i].0 == args[j].0 implies i == j by {
            assert(args[i].0 == call.args@[i].0@);
            assert(args[j].0 == call.args@[j].0@);
        }
        assert(crate::cql::stages::read::columns::of_parameters(args, all));
        assert(crate::cql::stages::read::columns::once_each(args));
    }
    Some((from, columns, delimiter, exclude_empty, trim))
}

/// Whether the names are all different, none empty and none a pattern.
#[verus_spec(r =>
    ensures
        r ==> columns@.map_values(|c: String| c@).no_duplicates(),
        r ==> forall|i: int| 0 <= i < columns@.len() ==> (#[trigger] columns@[i])@.len() > 0,
)]
fn distinct(columns: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|a: int| 0 <= a < i ==> (#[trigger] columns@[a])@.len() > 0,
            forall|a: int, b: int| 0 <= a < b < i ==> (#[trigger] columns@[a])@ != (#[trigger] columns@[b])@,
        decreases columns@.len() - i
    ))]
    while i < columns.len() {
        let chars = chars_of(columns[i].as_str());
        if chars.is_empty() {
            return false;
        }
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= chars@.len(),
            decreases chars@.len() - c
        ))]
        while c < chars.len() {
            if chars[c] == '*' {
                return false;
            }
            c += 1;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < columns@.len(),
                forall|a: int| 0 <= a < j ==> (#[trigger] columns@[a])@ != columns@[i as int]@,
            decreases i - j
        ))]
        while j < i {
            if columns[j].as_str() == columns[i].as_str() {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    proof! {
        let of = columns@.map_values(|c: String| c@);
        assert forall|a: int, b: int| 0 <= a < of.len() && 0 <= b < of.len() && a != b implies of[a] != of[b] by {
            if a < b {
                assert(columns@[a]@ != columns@[b]@);
            } else {
                assert(columns@[b]@ != columns@[a]@);
            }
        }
    }
    true
}

#[verus_verify]
impl Lowerer<'_> {
    /// The text of the field that `parseCsv()` reads.
    #[verus_spec(r =>
        requires
            from@.len() > 0,
        ensures
            text_is(self.plans(), self.query@, cols.layout(), r, from@),
    )]
    fn csv_text_term(&self, from: &str, cols: &Columns, at: ByteSpan) -> Term {
        let read = self.read(from, cols, at).0;
        let text = self.text_of(read, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger]
                (Place { query: self.query@, cols: cols.layout() }).sees(q, w, s) implies text_worth(
                w,
                s,
                text,
                formal::as_text(field(q, from@)),
            ) by {
                let v = field(q, from@);
                assert(worth(w, read, s, v));
                lemma_text_of(v);
            }
        }
        text
    }

    /// Stated and not proved yet: the term of what one column gets. A text without a
    /// quote is split at the delimiter; one with quotes is taken apart by its values,
    /// and LogScale is asked where a quote is one that no page explains.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            from@.len() > 0,
            text_is(self.plans(), self.query@, cols.layout(), *text, from@),
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r, value_says(from@, column as int, delimiter, trim, exclude_empty)),
            holds_field(self.plans(), self.query@, cols.layout(), value_says(from@, column as int, delimiter, trim, exclude_empty), false),
    )]
    #[expect(clippy::too_many_arguments, reason = "what its contract speaks of")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only its contract reads `from`")
    )]
    fn csv_value(
        &self,
        from: &str,
        text: &Term,
        column: usize,
        delimiter: char,
        trim: bool,
        exclude_empty: bool,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        self.csv_part(
            text,
            i64::try_from(column).unwrap_or(i64::MAX),
            &delimiter.to_string(),
            trim,
            exclude_empty,
            at,
        )
    }

    /// The term of one column: what it gets, or what it had.
    #[expect(
        clippy::too_many_arguments,
        reason = "what the proof of one column speaks of"
    )]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            from@.len() > 0,
            column@.len() > 0,
            text_is(self.plans(), self.query@, flow.cols.layout(), *text, from@),
        ensures
            worth_there(self.plans(), self.query@, flow.cols.layout(), r, column_says(from@, column@, k as int, delimiter, trim, exclude_empty)),
            holds_field(self.plans(), self.query@, flow.cols.layout(), column_says(from@, column@, k as int, delimiter, trim, exclude_empty), false),
    )]
    fn csv_column(
        &self,
        flow: &Flow,
        from: &str,
        text: &Term,
        column: &str,
        k: usize,
        delimiter: char,
        trim: bool,
        exclude_empty: bool,
        at: ByteSpan,
    ) -> Term {
        proof! { lemma_plans_vendors(*self); }
        let value = self.csv_value(
            from,
            text,
            k,
            delimiter,
            trim,
            exclude_empty,
            &flow.cols,
            at,
        );
        // A column that gets nothing keeps what it has.
        let old = self.read(column, &flow.cols, at).0;
        proof_decl! {
            let ghost (names, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost new_says = value_says(from@, k as int, delimiter, trim, exclude_empty);
            let ghost old_says: Says = |q: Asked| field(q, column@);
            let ghost (made, had) = (value, old);
        }
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger]
                (Place { query, cols }).sees(q, w, s) implies worth(w, had, s, old_says(q)) by {}
            lemma_worth_there(names, query, cols, had, old_says);
        }
        let both = vec![value, old];
        proof_decl! { let ghost given = both@; }
        let either = Term::call("coalesce", both);
        proof_decl! { let ghost called = either; }
        proof_decl! { let ghost is = column_says(from@, column@, k as int, delimiter, trim, exclude_empty); }
        proof! {
            assert(given =~= seq![made, had]);
            lemma_coalesce(names, query, cols, either, made, had, new_says, old_says);
            assert(is =~= (|q: Asked| or_else(new_says(q), old_says(q))));
            lemma_column_holds(names, query, cols, column@, new_says, is);
        }
        let r = term(&self.s, either, at);
        proof! { lemma_as_worth(names, query, cols, r, called, is); }
        r
    }

    /// `parseCsv()`, where its arguments are written out and its columns can be set.
    /// Whether it is lowered; if not, the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: Stage|
                    #[trigger] csv_means(*call, s) && final(flow).may() == flow::behind(old(flow).may(), s),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn csv_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((from, columns, delimiter, exclude_empty, trim)) = csv_asked(call) else {
            return false;
        };
        if !distinct(columns.as_slice()) {
            return false;
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= columns@.len(),
                forall|k: int| 0 <= k < next ==> can_set(flow.cols.layout(), (#[trigger] columns@[k])@),
            decreases columns@.len() - next
        ))]
        while next < columns.len() {
            if !settable(&flow.cols, columns[next].as_str()) {
                return false;
            }
            next += 1;
        }
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost cols = was.cols.layout();
            let ghost names_set = columns@.map_values(|c: String| c@);
            let ghost says: spec_fn(Asked) -> bool = |q: Asked|
                second(q.env, open_name("csv_zero"@)) ==> formal::as_text(field(q, from@)) is Some;
        }
        let text = self.csv_text_term(from.as_str(), &flow.cols, at);
        self.csv_filter(flow, from.as_str(), &text, at);
        let mut fields: Vec<Field> = Vec::new();
        let mut k = 0;
        proof_decl! {
            let ghost says_of: spec_fn(int) -> Says = |i: int|
                column_says(from@, columns@[i]@, i, delimiter, trim, exclude_empty);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                k <= columns@.len(),
                fields@.len() == k,
                self.query@ == query,
                self.plans() == plans,
                flow.cols.layout() == cols,
                from@.len() > 0,
                text_is(plans, query, cols, text, from@),
                forall|i: int| 0 <= i < columns@.len() ==> (#[trigger] columns@[i])@.len() > 0,
                forall|i: int|
                    0 <= i < k ==> {
                        &&& (#[trigger] fields@[i]).name@ == columns@[i]@
                        &&& !fields@[i].number
                        &&& worth_there(plans, query, cols, fields@[i].value, column_says(from@, columns@[i]@, i, delimiter, trim, exclude_empty))
                        &&& holds_field(plans, query, cols, column_says(from@, columns@[i]@, i, delimiter, trim, exclude_empty), false)
                    },
            decreases columns@.len() - k
        ))]
        while k < columns.len() {
            let value = self.csv_column(
                flow,
                from.as_str(),
                &text,
                columns[k].as_str(),
                k,
                delimiter,
                trim,
                exclude_empty,
                at,
            );
            fields.push(Field {
                name: columns[k].clone(),
                value,
                number: false,
            });
            k += 1;
        }
        proof_decl! {
            let ghost does = made_by(csv_to(from@, names_set, delimiter, exclude_empty, trim));
        }
        proof! {
            let now = flow.shape(query);
            assert(fields_of(fields@) =~= csv_fields(names_set));
            assert forall|i: int| 0 <= i < names_set.len() implies (#[trigger] names_set[i]).len() > 0 by {
                assert(columns@[i]@.len() > 0);
            }
            assert forall|i: int| 0 <= i < names_set.len() implies #[trigger] says_of(i)
                == column_says(from@, names_set[i], i, delimiter, trim, exclude_empty) by {}
            lemma_writes(plans, now, from@, names_set, delimiter, trim, exclude_empty, says_of);
            assert forall|i: int| 0 <= i < fields@.len() implies {
                &&& can_set(flow.cols.layout(), (#[trigger] fields@[i]).name@)
                &&& worth_there(plans, query, flow.cols.layout(), fields@[i].value, says_of(i))
                &&& holds_field(plans, query, flow.cols.layout(), says_of(i), fields@[i].number)
            } by {
                assert(fields@[i].name@ == columns@[i]@);
            }
        }
        proof_with! { Ghost(says_of), Ghost(does) }
        self.put_each(flow, at, fields);
        proof! {
            let meant = each_zero_or_one(csv_gives(from@, names_set, delimiter, exclude_empty, trim));
            lemma_csv_stage(flow.plan.formal(), plans, flow.shape(query), was.may(), query, cols, says, from@, names_set, delimiter, exclude_empty, trim);
            lemma_behind_closed(was.may(), meant);
            flow.said@ = flow::behind(was.may(), meant);
            assert(csv_means(*call, meant));
        }
        true
    }

    /// The filter before the `map`: whether an event without the field is kept is the
    /// profile's `csv_zero`.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            from@.len() > 0,
            text_is(self.plans(), self.query@, old(flow).cols.layout(), *text, from@),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == flow::behind(
                old(flow).may(),
                passing(self.query@, old(flow).cols.layout(), |q: Asked|
                    second(q.env, open_name("csv_zero"@)) ==> formal::as_text(field(q, from@)) is Some),
            ),
            final(flow).cols == old(flow).cols,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only its proof reads `from`")
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn csv_filter(&self, flow: &mut Flow, from: &str, text: &Term, at: ByteSpan) {
        let tested = text.again();
        proof_decl! { let ghost of = tested; }
        let there = put(&self.s, Predicate::present(tested), at);
        let any = put(&self.s, Predicate::literal(Truth::True), at);
        let why = self.unknown("csv_zero");
        proof_decl! { let ghost (a, b) = (any.formal(), there.formal()); }
        let open = Predicate::open(&why, any, there);
        proof_decl! { let ghost made = open; }
        let passes = put(&self.s, open, at);
        proof_decl! {
            let ghost (names, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost says: spec_fn(Asked) -> bool = |q: Asked|
                second(q.env, open_name("csv_zero"@)) ==> formal::as_text(field(q, from@)) is Some;
        }
        proof! {
            assert(true_there(names, query, cols, passes, says)) by {
                assert forall|w: World, here: Scope|
                    has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row)
                        implies #[trigger] true_when(
                    w,
                    passes,
                    here,
                    says(asked(ground(w), query, cols, here.row)),
                ) by {
                    let q = asked(ground(w), query, cols, here.row);
                    let value = held(formal::as_text(field(q, from@)));
                    assert(q.env == w.env);
                    assert((Place { query, cols }).sees(q, w, here));
                    assert(text_worth(w, here, *text, formal::as_text(field(q, from@))));
                    assert(worth(w, of, here, value));
                    assert forall|p: means::Predicate| #[trigger]
                        says_predicate(passes.formal(), p) implies tells(w, p, here, says(q)) by {
                        assert(says_predicate(made.formal(), p));
                        let chosen = p->Open_0;
                        let (x, y) = (chosen.candidates->0[0], chosen.candidates->0[1]);
                        assert(x == means::Predicate::Lit(Truth::True));
                        lemma_literal_tells(w, Truth::True, here);
                        let (one, empty) = (y->Present_0, y->Present_1);
                        lemma_present_tells(w, one, here, value);
                        lemma_open_tells(w, chosen, here, true, formal::as_text(field(q, from@)) is Some);
                    }
                }
            }
        }
        proof_decl! { let ghost was = *flow; }
        proof_with! { Ghost(says) }
        self.filter(flow, at, passes);
        proof! { lemma_behind_closed(was.may(), passing(query, cols, says)); }
    }
}
