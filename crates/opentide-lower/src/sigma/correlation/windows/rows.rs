//! The proof of the two windows: what each aggregate that is made reads of a row, and that the
//! rows of the windows have the numbers of their hits.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Fate, Scope, Stop};
use opentide_semantics::form::{self, readers};
use opentide_semantics::json as formal;
use opentide_semantics::json::as_text;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
use opentide_semantics::meaning::{World, term};
use opentide_semantics::module as means;
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
use opentide_semantics::value::{
    Order, Record, Text, Value, column, holds, in_order, one, over, texts, value_at, with,
};
use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

use super::super::super::correlated::{fields_of, percent};
use super::super::says::{seen, value_column};
use super::can_count;
use crate::form::{Agg, Aggregate, Predicate, Term, Unknown, Value as _};
use crate::made::nodes::aggregate_json;
use crate::made::{
    call_json, cases_say, each, each_says, lemma_absent, lemma_read_term, lemma_there, open_json,
    says, says_function, says_term, terms_say,
};
use crate::told::windowed::reads_row;
use crate::told::{gives, lemma_all_tells, lemma_each, lemma_present_tells, tells, there};

/// The names of keys and of functions, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- what is counted ----
/// What an aggregate reads of each row.
pub ghost enum Says {
    /// A column.
    Column(Text),
    /// The values of some columns as one, where each is there.
    Whole(Seq<Text>),
    /// The values of some columns, each marked as there or not.
    Marked(Seq<Text>),
}

/// How it puts them together.
pub ghost enum How {
    /// How many different ones.
    Distinct,
    /// Their sum.
    Sum,
    /// Their mean.
    Avg,
    /// The value below which so many in a hundred lie.
    Percentile(int),
    /// The least.
    Min,
}

/// An aggregate.
pub ghost struct Count {
    pub how: How,
    pub of: Says,
}

/// A value as `concat` and `coalesce` mark it.
pub open spec fn marked(v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Str("="@ + s),
        None => Value::Str(Seq::empty()),
    }
}

/// Some values as one, where each is there.
pub open spec fn whole_of(all: Seq<Value>) -> Value {
    if forall|i: int| 0 <= i < all.len() ==> there(#[trigger] all[i]) {
        Value::List(all)
    } else {
        Value::Missing
    }
}

/// What a row has under some names.
pub open spec fn under_names(names: Seq<Text>, row: Record) -> Seq<Value> {
    names.map_values(|n: Text| seen(row, n))
}

/// What is read of a row.
pub open spec fn read_of(of: Says) -> spec_fn(Record) -> Value {
    |row: Record|
        match of {
            Says::Column(name) => seen(row, name),
            Says::Whole(names) => whole_of(under_names(names, row)),
            Says::Marked(names) => Value::List(
                under_names(names, row).map_values(|v: Value| marked(v)),
            ),
        }
}

/// The columns of the values of some fields.
pub open spec fn column_names(fields: Seq<Word>) -> Seq<Text> {
    fields.map_values(|f: Word| value_column(f.text@))
}

/// A reading of one aggregate.
pub open spec fn one_reading(how: How, of: Says) -> Seq<Seq<Count>> {
    seq![seq![Count { how, of }]]
}

/// The readings of a `value_count`.
pub open spec fn distinct_plan(fields: Seq<Word>) -> Seq<Seq<Count>> {
    if fields.len() == 1 {
        one_reading(How::Distinct, Says::Column(value_column(fields[0].text@)))
    } else {
        seq![
            seq![Count { how: How::Distinct, of: Says::Whole(column_names(fields)) }],
            seq![Count { how: How::Distinct, of: Says::Marked(column_names(fields)) }],
            fields.map_values(
                |f: Word| Count { how: How::Distinct, of: Says::Column(value_column(f.text@)) },
            ),
        ]
    }
}

/// The aggregates of a correlation, by reading.
pub open spec fn plan_of(of: Correlation) -> Seq<Seq<Count>> {
    let kind = of.kind->0.text@;
    let fields = fields_of(of);
    let number = Says::Column(value_column(fields[0].text@));
    if kind == "temporal"@ {
        one_reading(How::Distinct, Says::Column("sigma::rule"@))
    } else if kind == "event_count"@ {
        one_reading(How::Distinct, Says::Column("$id"@))
    } else if kind == "value_count"@ {
        distinct_plan(fields)
    } else if kind == "value_sum"@ {
        one_reading(How::Sum, number)
    } else if kind == "value_avg"@ {
        one_reading(How::Avg, number)
    } else if kind == "value_median"@ {
        one_reading(How::Percentile(50), number)
    } else {
        one_reading(How::Percentile(percent(of)->0), number)
    }
}

/// The words of the types, letter by letter.
pub(in super::super) proof fn lemma_kinds()
    ensures
        "temporal"@ != "temporal_ordered"@,
        "temporal"@ != "event_count"@,
        "temporal"@ != "value_count"@,
        "temporal"@ != "value_sum"@,
        "temporal"@ != "value_avg"@,
        "temporal"@ != "value_median"@,
        "temporal"@ != "value_percentile"@,
        "temporal_ordered"@ != "event_count"@,
        "temporal_ordered"@ != "value_count"@,
        "temporal_ordered"@ != "value_sum"@,
        "temporal_ordered"@ != "value_avg"@,
        "temporal_ordered"@ != "value_median"@,
        "temporal_ordered"@ != "value_percentile"@,
        "event_count"@ != "value_count"@,
        "event_count"@ != "value_sum"@,
        "event_count"@ != "value_avg"@,
        "event_count"@ != "value_median"@,
        "event_count"@ != "value_percentile"@,
        "value_count"@ != "value_sum"@,
        "value_count"@ != "value_avg"@,
        "value_count"@ != "value_median"@,
        "value_count"@ != "value_percentile"@,
        "value_sum"@ != "value_avg"@,
        "value_sum"@ != "value_median"@,
        "value_sum"@ != "value_percentile"@,
        "value_avg"@ != "value_median"@,
        "value_avg"@ != "value_percentile"@,
        "value_median"@ != "value_percentile"@,
{
    letters!["temporal" "temporal_ordered" "event_count" "value_count" "value_sum" "value_avg"
        "value_median" "value_percentile"];
    assert("temporal"@.len() == 8);
    assert("temporal_ordered"@.len() == 16);
    assert("event_count"@[0] == 'e');
    assert("value_count"@[6] == 'c');
    assert("value_sum"@[6] == 's');
    assert("value_avg"@[6] == 'a');
    assert("value_median"@[6] == 'm');
    assert("value_percentile"@[6] == 'p');
    assert("temporal"@[0] == 't');
    assert("temporal_ordered"@[0] == 't');
}

// ---- the drafts ----
/// Whether a draft of a term, if it is read at all, reads this of each row.
pub open spec fn says_reading(j: formal::Json, of: Says) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(j, x) ==> forall|w: World| #[trigger] reads_row(w, x, read_of(of))
}

/// Whether a draft of a term is that of a column.
pub open spec fn is_column(j: formal::Json, name: Text) -> bool {
    forall|x: means::Term| #[trigger] says_term(j, x) ==> x == means::Term::Field(name, None)
}

/// Whether a draft of a predicate asks whether a column is there.
pub open spec fn is_present(j: formal::Json, name: Text) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(j, p) ==> p == means::Predicate::Present(
            means::Term::Field(name, None),
            means::Choice::Set(false),
        )
}

/// Whether a draft of a term marks the value of a column.
pub open spec fn is_marked_term(j: formal::Json, name: Text) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(j, x) ==> forall|w: World| #[trigger] reads_row(w, x, mark_read(name))
}

/// Whether a value is one of some that a product picks from.
pub open spec fn opens_to(j: formal::Json, name: Text, of: Seq<formal::Json>) -> bool {
    exists|why: Unknown| #[trigger]
        why.name() == "sigma:"@ + name && j == open_json(why, formal::Json::List(of))
}

/// The ways to find a percentile.
pub open spec fn methods() -> Seq<formal::Json> {
    seq![crate::words::Method::Nearest.formal(), crate::words::Method::Linear.formal()]
}

/// Whether an aggregate is made as a percentile of a term.
pub open spec fn is_percentile(agg: Agg, of: Term, p: int) -> bool {
    agg matches Agg::Percentile(t, n, method) && t == of && opentide_mir::json(n)
        == formal::Json::Int(p) && opens_to(method.formal(), "percentile"@, methods())
}

/// Whether an aggregate is made as one that counts so.
pub open spec fn drafts(agg: Agg, c: Count) -> bool {
    &&& agg.reads() matches Some(t) && says_reading(t.formal(), c.of)
    &&& match c.how {
        How::Distinct => agg matches Agg::Distinct(_),
        How::Sum => agg matches Agg::Sum(_),
        How::Avg => agg matches Agg::Avg(_),
        How::Min => agg matches Agg::Min(_),
        How::Percentile(p) => agg matches Agg::Percentile(_, n, method) && opentide_mir::json(n)
            == formal::Json::Int(p) && opens_to(method.formal(), "percentile"@, methods()),
    }
}

/// Whether the aggregates are made as a plan says, by reading.
pub open spec fn drafts_are(counts: Seq<Vec<Agg>>, plan: Seq<Seq<Count>>) -> bool {
    &&& counts.len() == plan.len()
    &&& forall|i: int| 0 <= i < counts.len() ==> (#[trigger] counts[i])@.len() == plan[i].len()
    &&& forall|i: int, k: int|
        0 <= i < counts.len() && 0 <= k < counts[i]@.len() ==> drafts(
            #[trigger] counts[i]@[k],
            plan[i][k],
        )
}

/// One reading of one aggregate.
pub proof fn lemma_one_draft(counts: Seq<Vec<Agg>>, plan: Seq<Seq<Count>>)
    requires
        counts.len() == 1,
        counts[0]@.len() == 1,
        plan.len() == 1,
        plan[0].len() == 1,
        drafts(counts[0]@[0], plan[0][0]),
    ensures
        drafts_are(counts, plan),
{
}

/// The three readings of several fields.
pub proof fn lemma_three_drafts(counts: Seq<Vec<Agg>>, fields: Seq<Word>)
    requires
        fields.len() > 1,
        counts.len() == 3,
        counts[0]@.len() == 1,
        counts[0]@[0] matches Agg::Distinct(t) && says_reading(
            t.formal(),
            Says::Whole(column_names(fields)),
        ),
        counts[1]@.len() == 1,
        counts[1]@[0] matches Agg::Distinct(t) && says_reading(
            t.formal(),
            Says::Marked(column_names(fields)),
        ),
        counts[2]@.len() == fields.len(),
        forall|k: int|
            0 <= k < fields.len() ==> drafts(#[trigger] counts[2]@[k], distinct_plan(fields)[2][k]),
    ensures
        drafts_are(counts, distinct_plan(fields)),
{
    let plan = distinct_plan(fields);
    assert forall|i: int| 0 <= i < counts.len() implies (#[trigger] counts[i])@.len()
        == plan[i].len() by {}
    assert forall|i: int, k: int| 0 <= i < counts.len() && 0 <= k < counts[i]@.len() implies drafts(
        #[trigger] counts[i]@[k],
        plan[i][k],
    ) by {}
}

// ---- what a term reads ----
/// A column.
pub proof fn lemma_reads_column(w: World, name: Text)
    ensures
        reads_row(w, means::Term::Field(name, None), read_of(Says::Column(name))),
{
    let x = means::Term::Field(name, None);
    let read = read_of(Says::Column(name));
    reveal(gives);
    assert forall|at: Scope| #[trigger] gives(w, x, at, read(at.row)) by {
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (term(
            w,
            x,
            here,
        ) matches Ok(u) && u == read(at.row)) by {
            opentide_semantics::spelled::lemma_field(w, name, None, here);
        }
    }
}

/// A draft of a column.
pub proof fn lemma_field_reads(j: formal::Json, name: Text)
    requires
        is_column(j, name),
    ensures
        says_reading(j, Says::Column(name)),
{
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies forall|w: World| #[trigger]
        reads_row(w, x, read_of(Says::Column(name))) by {
        assert forall|w: World| #[trigger] reads_row(w, x, read_of(Says::Column(name))) by {
            lemma_reads_column(w, name);
        }
    }
}

/// The functions that several fields are read with.
proof fn lemma_function(name: Text, args: formal::Json, f: means::Function)
    requires
        says_function(call_json(name, args), f),
        name == "list"@ || name == "concat"@ || name == "coalesce"@,
    ensures
        name == "list"@ ==> f == means::Function::List,
        name == "concat"@ ==> f == (means::Function::Concat {
            missing: means::Choice::Set("spread"@),
        }),
        name == "coalesce"@ ==> f == (means::Function::Coalesce {
            empty: means::Choice::Set(false),
        }),
{
    letters!["call" "args" "lists" "missing" "empty" "at" "via" "written" "lower" "upper" "length"
        "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add"
        "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round"
        "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "exp" "sin" "cos" "tan" "asin"
        "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor" "format_time" "list" "size" "index_of"
        "slice" "type_of" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip"
        "list_map" "list_filter" "entries" "get" "has" "keys" "values" "merge" "parse_json"
        "to_json" "parse_url" "parse_path" "parse_command_line" "parse_kv" "base64_encode"
        "base64_decode" "hex_encode" "hex_decode" "url_decode" "md5" "sha1" "sha256" "ip_in_cidr"];
    let j = call_json(name, args);
    let of = j->Object_0;
    reveal(says_function);
    let deep = choose|deep: nat| #[trigger] form::function_form(readers(deep), j) == Some(f);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    reveal(form::function_form);
    reveal(form::concat_form);
    reveal(form::coalesce_form);
    let r = readers(deep);
    assert(opentide_semantics::canonical::get(j, "call"@) == Some(formal::Json::Str(name)));
    if name == "list"@ {
        assert(form::function_form(r, j) == form::plain(j, means::Function::List));
    } else if name == "concat"@ {
        assert(form::function_form(r, j) == form::concat_form(r, j));
    } else {
        assert(form::function_form(r, j) == form::coalesce_form(r, j));
    }
}

/// Every value is there, so `list` keeps each.
proof fn lemma_present_all(v: Seq<Value>)
    requires
        forall|i: int| 0 <= i < v.len() ==> !((#[trigger] v[i]) is Missing),
    ensures
        opentide_semantics::function::present(v) == v,
    decreases v.len(),
{
    reveal(Seq::filter);
    if v.len() > 0 {
        let less = v.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies !((#[trigger] less[i]) is Missing) by {
            assert(less[i] == v[i]);
        }
        lemma_present_all(less);
        assert(v[v.len() - 1] == v.last());
        assert(less.push(v.last()) =~= v);
    } else {
        assert(opentide_semantics::function::present(v) =~= v);
    }
}

/// What `list` gives of values that are all there.
proof fn lemma_list_of(w: World, xs: Seq<means::Term>, values: Seq<Value>, at: Scope)
    requires
        xs.len() == values.len(),
        forall|i: int, here: Scope|
            0 <= i < xs.len() && here.row == at.row && here.of == at.of && here.params == at.params
                && here.elements == at.elements ==> #[trigger] term(w, xs[i], here) == Ok::<
                Value,
                Stop,
            >(values[i]),
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is Missing),
    ensures
        term(w, means::Term::Call(means::Function::List, xs, false), at) == Ok::<Value, Stop>(
            Value::List(values),
        ),
{
    let f = means::Function::List;
    opentide_semantics::spelled::lemma_call(w, f, xs, false, at);
    let g = opentide_semantics::spelled::nth_term(w, xs, at);
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] g(i) == Ok::<Value, Stop>(
        values[i],
    ) by {
        assert(term(w, xs[i], at.part(i as nat)) == Ok::<Value, Stop>(values[i]));
    }
    lemma_each(xs.len(), g);
    if let Ok(found) = opentide_semantics::env::each(xs.len(), g) {
        assert forall|i: int| 0 <= i < found.len() implies #[trigger] found[i] == values[i] by {
            assert(g(i) == Ok::<Value, Stop>(found[i]));
        }
        assert(found =~= values);
    }
    reveal(opentide_semantics::function::call);
    lemma_present_all(values);
}

/// What a column term gives in any place that reads as this one.
proof fn lemma_column_here(w: World, name: Text, at: Scope)
    ensures
        forall|here: Scope|
            here.row == at.row ==> #[trigger] term(w, means::Term::Field(name, None), here) == Ok::<
                Value,
                Stop,
            >(seen(at.row, name)),
{
    assert forall|here: Scope| here.row == at.row implies #[trigger] term(
        w,
        means::Term::Field(name, None),
        here,
    ) == Ok::<Value, Stop>(seen(at.row, name)) by {
        opentide_semantics::spelled::lemma_field(w, name, None, here);
    }
}

/// The values of several columns as one, where each is there: the term that says so.
proof fn lemma_reads_whole(
    w: World,
    names: Seq<Text>,
    tests: Seq<means::Predicate>,
    xs: Seq<means::Term>,
    x: means::Term,
)
    requires
        tests.len() == names.len(),
        xs.len() == names.len(),
        forall|i: int|
            0 <= i < names.len() ==> #[trigger] tests[i] == means::Predicate::Present(
                means::Term::Field(names[i], None),
                means::Choice::Set(false),
            ),
        forall|i: int|
            0 <= i < names.len() ==> #[trigger] xs[i] == means::Term::Field(names[i], None),
        x matches means::Term::Choose(cases, other) && other is None && cases == seq![
            (means::Predicate::All(tests), means::Term::Call(means::Function::List, xs, false)),
        ],
    ensures
        reads_row(w, x, read_of(Says::Whole(names))),
{
    let read = read_of(Says::Whole(names));
    let cases = x->Choose_0;
    reveal(gives);
    assert forall|at: Scope| #[trigger] gives(w, x, at, read(at.row)) by {
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (term(
            w,
            x,
            here,
        ) matches Ok(u) && u == read(at.row)) by {
            lemma_whole_at(w, names, tests, xs, here);
            opentide_semantics::spelled::lemma_choose(w, cases, None, here);
            opentide_semantics::spelled::lemma_case(w, cases, here, 0);
            opentide_semantics::spelled::lemma_case(w, cases, here, 1);
        }
    }
}

/// The parts of that term at one place.
proof fn lemma_whole_at(
    w: World,
    names: Seq<Text>,
    tests: Seq<means::Predicate>,
    xs: Seq<means::Term>,
    at: Scope,
)
    requires
        tests.len() == names.len(),
        xs.len() == names.len(),
        forall|i: int|
            0 <= i < names.len() ==> #[trigger] tests[i] == means::Predicate::Present(
                means::Term::Field(names[i], None),
                means::Choice::Set(false),
            ),
        forall|i: int|
            0 <= i < names.len() ==> #[trigger] xs[i] == means::Term::Field(names[i], None),
    ensures
        ({
            let values = under_names(names, at.row);
            let all = forall|i: int| 0 <= i < values.len() ==> there(#[trigger] values[i]);
            &&& opentide_semantics::meaning::pred(
                w,
                means::Predicate::All(tests),
                at.part(0),
            ) matches Ok(t) && (t is True <==> all)
            &&& all ==> term(w, means::Term::Call(means::Function::List, xs, false), at.part(0))
                == Ok::<Value, Stop>(Value::List(values))
        }),
{
    let values = under_names(names, at.row);
    let all = forall|i: int| 0 <= i < values.len() ==> there(#[trigger] values[i]);
    let here = at.part(0);
    let holds_each = values.map_values(|v: Value| there(v));
    assert forall|i: int| 0 <= i < tests.len() implies tells(
        w,
        #[trigger] tests[i],
        here,
        holds_each[i],
    ) by {
        let name = names[i];
        let field = means::Term::Field(name, None);
        assert(gives(w, field, here, values[i])) by {
            reveal(gives);
            lemma_column_here(w, name, here);
        }
        lemma_present_tells(w, field, here, values[i]);
    }
    lemma_all_tells(w, tests, here, holds_each);
    assert((forall|i: int| 0 <= i < holds_each.len() ==> holds_each[i]) == all) by {
        if all {
            assert forall|i: int| 0 <= i < holds_each.len() implies holds_each[i] by {
                assert(there(values[i]));
            }
        }
        if forall|i: int| 0 <= i < holds_each.len() ==> holds_each[i] {
            assert forall|i: int| 0 <= i < values.len() implies there(#[trigger] values[i]) by {
                assert(holds_each[i]);
            }
        }
    }
    assert(crate::told::alike(here, here));
    reveal(tells);
    if all {
        assert forall|i: int, s: Scope|
            0 <= i < xs.len() && s.row == here.row && s.of == here.of && s.params == here.params
                && s.elements == here.elements implies #[trigger] term(w, xs[i], s) == Ok::<
            Value,
            Stop,
        >(values[i]) by {
            lemma_column_here(w, names[i], here);
            assert(xs[i] == means::Term::Field(names[i], None));
        }
        assert forall|i: int| 0 <= i < values.len() implies !((
        #[trigger] values[i]) is Missing) by {
            assert(there(values[i]));
        }
        lemma_list_of(w, xs, values, here);
    }
}

/// The draft of the values of several fields as one.
pub proof fn lemma_whole_reads(
    j: formal::Json,
    when: Predicate,
    then: Term,
    tests: Seq<Predicate>,
    columns: Seq<Term>,
    fields: Seq<Word>,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(j, x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(when, then)],
                ps,
            ) && other is None),
        forall|p: means::Predicate| #[trigger]
            says(when.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                tests,
                ps,
            )),
        forall|x: means::Term| #[trigger]
            says_term(then.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(columns),
                xs,
            ) && says_function(call_json("list"@, each(columns)), f)),
        tests.len() == fields.len(),
        columns.len() == fields.len(),
        forall|k: int|
            0 <= k < fields.len() ==> is_present(
                (#[trigger] tests[k]).formal(),
                value_column(fields[k].text@),
            ),
        forall|k: int|
            0 <= k < fields.len() ==> is_column(
                (#[trigger] columns[k]).formal(),
                value_column(fields[k].text@),
            ),
    ensures
        says_reading(j, Says::Whole(column_names(fields))),
{
    let names = column_names(fields);
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies forall|w: World| #[trigger]
        reads_row(w, x, read_of(Says::Whole(names))) by {
        let cases = x->Choose_0;
        assert(cases.len() == 1);
        assert(seq![(when, then)][0] == (when, then));
        assert(says(when.formal(), cases[0].0));
        assert(says_term(then.formal(), cases[0].1));
        let qs = cases[0].0->All_0;
        let f = cases[0].1->Call_0;
        let xs = cases[0].1->Call_1;
        lemma_function("list"@, each(columns), f);
        assert forall|i: int| 0 <= i < names.len() implies #[trigger] qs[i]
            == means::Predicate::Present(
            means::Term::Field(names[i], None),
            means::Choice::Set(false),
        ) by {
            assert(says(tests[i].formal(), qs[i]));
            assert(is_present(tests[i].formal(), value_column(fields[i].text@)));
        }
        assert forall|i: int| 0 <= i < names.len() implies #[trigger] xs[i] == means::Term::Field(
            names[i],
            None,
        ) by {
            assert(each(columns)->List_0[i] == columns[i].formal());
            assert(says_term(columns[i].formal(), xs[i]));
            assert(is_column(columns[i].formal(), value_column(fields[i].text@)));
        }
        assert(cases =~= seq![
            (means::Predicate::All(qs), means::Term::Call(means::Function::List, xs, false)),
        ]);
        assert forall|w: World| #[trigger] reads_row(w, x, read_of(Says::Whole(names))) by {
            lemma_reads_whole(w, names, qs, xs, x);
        }
    }
}

/// What the term that marks a column reads of each row.
pub open spec fn mark_read(name: Text) -> spec_fn(Record) -> Value {
    |row: Record| marked(seen(row, name))
}

/// What the parts of the term that marks a column give at one place.
proof fn lemma_marked_at(
    w: World,
    name: Text,
    f: means::Function,
    g: means::Function,
    equals: means::Term,
    value: means::Term,
    nothing: means::Term,
    at: Scope,
)
    requires
        f == (means::Function::Concat { missing: means::Choice::Set("spread"@) }),
        g == (means::Function::Coalesce { empty: means::Choice::Set(false) }),
        equals == means::Term::Const(Value::Str("="@)),
        value == means::Term::Field(name, None),
        nothing == means::Term::Const(Value::Str(""@)),
    ensures
        term(
            w,
            means::Term::Call(
                g,
                seq![means::Term::Call(f, seq![equals, value], false), nothing],
                false,
            ),
            at,
        ) == Ok::<Value, Stop>(marked(seen(at.row, name))),
{
    let v = seen(at.row, name);
    let inner = means::Term::Call(f, seq![equals, value], false);
    let outer = seq![inner, nothing];
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    let first = match as_text(v) {
        Some(s) => Value::Str("="@ + s),
        None => Value::Missing,
    };
    assert(term(w, inner, at.part(0)) == Ok::<Value, Stop>(first)) by {
        lemma_concat_at(w, name, f, equals, value, at.part(0));
    }
    assert(term(w, nothing, at.part(1)) == Ok::<Value, Stop>(Value::Str(""@))) by {
        opentide_semantics::spelled::lemma_const(w, Value::Str(""@), at.part(1));
    }
    let given = seq![first, Value::Str(""@)];
    assert(outer[0] == inner && outer[1] == nothing);
    lemma_call_of(w, g, outer, given, at);
    lemma_coalesce(
        w.env,
        first,
        Value::Str(""@),
        opentide_semantics::spelled::inner_of(w, g, at.part(outer.len())),
    );
}

/// A call of two terms is the function of their values.
proof fn lemma_call_of(
    w: World,
    f: means::Function,
    args: Seq<means::Term>,
    values: Seq<Value>,
    at: Scope,
)
    requires
        args.len() == 2,
        values.len() == 2,
        term(w, args[0], at.part(0)) == Ok::<Value, Stop>(values[0]),
        term(w, args[1], at.part(1)) == Ok::<Value, Stop>(values[1]),
    ensures
        term(w, means::Term::Call(f, args, false), at) == opentide_semantics::function::call(
            w.env,
            f,
            values,
            false,
            opentide_semantics::spelled::inner_of(w, f, at.part(args.len())),
        ),
{
    opentide_semantics::spelled::lemma_call(w, f, args, false, at);
    let h = opentide_semantics::spelled::nth_term(w, args, at);
    assert forall|i: int| 0 <= i < 2 implies #[trigger] h(i) == Ok::<Value, Stop>(values[i]) by {
        if i == 0 {
        } else {
            assert(i == 1);
        }
    }
    lemma_each(args.len(), h);
    if let Ok(found) = opentide_semantics::env::each(args.len(), h) {
        assert forall|i: int| 0 <= i < found.len() implies #[trigger] found[i] == values[i] by {
            assert(h(i) == Ok::<Value, Stop>(found[i]));
        }
        assert(found =~= values);
    }
}

/// `coalesce` of a value and one that is there.
proof fn lemma_coalesce(e: Env, a: Value, b: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        !(b is Missing),
    ensures
        opentide_semantics::function::call(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![a, b],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            if a is Missing {
                b
            } else {
                a
            },
        ),
{
    reveal(opentide_semantics::function::call);
    reveal_with_fuel(Seq::filter, 3);
    let keep = |v: Value|
        !(v is Missing) && !(opentide_semantics::env::taken(e, means::Choice::Set(false)) && one(v)
            == Value::Str(Seq::empty()));
    let all = seq![a, b];
    assert(all.drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::empty());
    assert(all.last() == b);
    assert(seq![a].last() == a);
    let left = all.filter(keep);
    if a is Missing {
        assert(left =~= seq![b]);
    } else {
        assert(left =~= seq![a, b]);
    }
}

/// `concat` of `=` and a value that is no list of one.
proof fn lemma_concat_value(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        one(v) == v,
    ensures
        opentide_semantics::function::call(
            e,
            means::Function::Concat { missing: means::Choice::Set("spread"@) },
            seq![Value::Str("="@), v],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            match as_text(v) {
                Some(s) => Value::Str("="@ + s),
                None => Value::Missing,
            },
        ),
{
    let f = means::Function::Concat { missing: means::Choice::Set("spread"@) };
    let given = seq![Value::Str("="@), v];
    let ones = given.map_values(|x: Value| one(x));
    assert(one(Value::Str("="@)) == Value::Str("="@));
    assert(ones =~= given);
    assert(!opentide_semantics::function::reads_lists(f));
    assert(opentide_semantics::env::taken(e, means::Choice::Set("spread"@)) == "spread"@);
    assert(given[1] == v);
    assert(opentide_semantics::function::some_missing(given) == (v is Missing));
    assert(opentide_semantics::function::some_list(given, 0) == (v is List));
    if !(v is Missing) && !(v is List) {
        lemma_concat_texts(e, v, inner);
    } else {
        assert(as_text(v) is None);
    }
    reveal(opentide_semantics::function::call);
}

/// The text that `concat` of `=` and a value makes.
proof fn lemma_concat_texts(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        one(v) == v,
    ensures
        opentide_semantics::function::function(
            e,
            means::Function::Concat { missing: means::Choice::Set("spread"@) },
            seq![Value::Str("="@), v],
            inner,
        ) == Ok::<Value, Stop>(
            match as_text(v) {
                Some(s) => Value::Str("="@ + s),
                None => Value::Missing,
            },
        ),
{
    let given = seq![Value::Str("="@), v];
    assert(as_text(Value::Str("="@)) == Some("="@));
    reveal_with_fuel(opentide_semantics::function::all_texts, 3);
    assert(given.drop_last() =~= seq![Value::Str("="@)]);
    assert(seq![Value::Str("="@)].drop_last() =~= Seq::empty());
    reveal_with_fuel(opentide_semantics::text::joined, 3);
    if let Some(s) = as_text(v) {
        let parts = seq!["="@, s];
        assert(opentide_semantics::function::all_texts(given) =~= Some(parts));
        assert(parts.drop_last() =~= seq!["="@]);
        assert(opentide_semantics::text::joined(parts, Seq::empty()) =~= "="@ + s);
    } else {
        assert(opentide_semantics::function::all_texts(given) is None);
    }
    reveal(opentide_semantics::function::function);
}

/// `concat` of `=` and a column.
proof fn lemma_concat_at(
    w: World,
    name: Text,
    f: means::Function,
    equals: means::Term,
    value: means::Term,
    at: Scope,
)
    requires
        f == (means::Function::Concat { missing: means::Choice::Set("spread"@) }),
        equals == means::Term::Const(Value::Str("="@)),
        value == means::Term::Field(name, None),
    ensures
        term(w, means::Term::Call(f, seq![equals, value], false), at) == Ok::<Value, Stop>(
            match as_text(seen(at.row, name)) {
                Some(s) => Value::Str("="@ + s),
                None => Value::Missing,
            },
        ),
{
    let v = seen(at.row, name);
    let args = seq![equals, value];
    assert(args[0] == equals && args[1] == value);
    opentide_semantics::spelled::lemma_const(w, Value::Str("="@), at.part(0));
    opentide_semantics::spelled::lemma_field(w, name, None, at.part(1));
    let given = seq![Value::Str("="@), v];
    lemma_call_of(w, f, args, given, at);
    opentide_semantics::value::lemma_one_is_settled(column(Value::Map(at.row), name));
    lemma_concat_value(w.env, v, opentide_semantics::spelled::inner_of(w, f, at.part(args.len())));
}

/// The draft of a column's marked value.
pub proof fn lemma_marked_term(
    j: formal::Json,
    equals: Term,
    value: Term,
    of: Term,
    nothing: Term,
    name: Text,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(equals.formal(), x) ==> x == means::Term::Const(Value::Str("="@)),
        is_column(value.formal(), name),
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![equals, value]),
                xs,
            ) && says_function(call_json("concat"@, each(seq![equals, value])), f)),
        forall|x: means::Term| #[trigger]
            says_term(nothing.formal(), x) ==> x == means::Term::Const(Value::Str(""@)),
        forall|x: means::Term| #[trigger]
            says_term(j, x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of, nothing]),
                xs,
            ) && says_function(call_json("coalesce"@, each(seq![of, nothing])), f)),
    ensures
        is_marked_term(j, name),
{
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies forall|w: World| #[trigger]
        reads_row(w, x, mark_read(name)) by {
        let g = x->Call_0;
        let outer = x->Call_1;
        let parts = each(seq![of, nothing])->List_0;
        assert(parts[0] == of.formal() && parts[1] == nothing.formal());
        assert(says_term(of.formal(), outer[0]));
        assert(says_term(nothing.formal(), outer[1]));
        lemma_function("coalesce"@, each(seq![of, nothing]), g);
        let f = outer[0]->Call_0;
        let inner = outer[0]->Call_1;
        let below = each(seq![equals, value])->List_0;
        assert(below[0] == equals.formal() && below[1] == value.formal());
        assert(says_term(equals.formal(), inner[0]));
        assert(says_term(value.formal(), inner[1]));
        lemma_function("concat"@, each(seq![equals, value]), f);
        let (a, b, c) = (inner[0], inner[1], outer[1]);
        assert(inner =~= seq![a, b]);
        assert(outer =~= seq![means::Term::Call(f, seq![a, b], false), c]);
        assert forall|w: World| #[trigger] reads_row(w, x, mark_read(name)) by {
            reveal(gives);
            assert forall|at: Scope| #[trigger] gives(w, x, at, mark_read(name)(at.row)) by {
                assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (term(
                    w,
                    x,
                    here,
                ) matches Ok(u) && u == mark_read(name)(at.row)) by {
                    lemma_marked_at(w, name, f, g, a, b, c, here);
                }
            }
        }
    }
    assert(is_marked_term(j, name)) by {
        assert forall|x: means::Term| #[trigger] says_term(j, x) implies forall|w: World|
         #[trigger]
            reads_row(w, x, mark_read(name)) by {}
    }
}

/// The values of several columns, each marked: the term that says so.
proof fn lemma_reads_marked(w: World, names: Seq<Text>, xs: Seq<means::Term>)
    requires
        xs.len() == names.len(),
        forall|i: int| 0 <= i < xs.len() ==> reads_row(w, #[trigger] xs[i], mark_read(names[i])),
    ensures
        reads_row(
            w,
            means::Term::Call(means::Function::List, xs, false),
            read_of(Says::Marked(names)),
        ),
{
    let x = means::Term::Call(means::Function::List, xs, false);
    let read = read_of(Says::Marked(names));
    reveal(gives);
    assert forall|at: Scope| #[trigger] gives(w, x, at, read(at.row)) by {
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (term(
            w,
            x,
            here,
        ) matches Ok(u) && u == read(at.row)) by {
            let values = under_names(names, here.row).map_values(|v: Value| marked(v));
            assert forall|i: int, s: Scope|
                0 <= i < xs.len() && s.row == here.row && s.of == here.of && s.params == here.params
                    && s.elements == here.elements implies #[trigger] term(w, xs[i], s) == Ok::<
                Value,
                Stop,
            >(values[i]) by {
                assert(reads_row(w, xs[i], mark_read(names[i])));
                assert(gives(w, xs[i], here, mark_read(names[i])(here.row)));
                assert(crate::told::alike(s, here));
            }
            lemma_list_of(w, xs, values, here);
        }
    }
}

/// The draft of the marked values of several fields.
pub proof fn lemma_marked_reads(j: formal::Json, all: Seq<Term>, fields: Seq<Word>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(j, x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(all),
                xs,
            ) && says_function(call_json("list"@, each(all)), f)),
        all.len() == fields.len(),
        forall|k: int|
            0 <= k < fields.len() ==> is_marked_term(
                (#[trigger] all[k]).formal(),
                value_column(fields[k].text@),
            ),
    ensures
        says_reading(j, Says::Marked(column_names(fields))),
{
    let names = column_names(fields);
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies forall|w: World| #[trigger]
        reads_row(w, x, read_of(Says::Marked(names))) by {
        let f = x->Call_0;
        let xs = x->Call_1;
        lemma_function("list"@, each(all), f);
        assert forall|w: World| #[trigger] reads_row(w, x, read_of(Says::Marked(names))) by {
            assert forall|i: int| 0 <= i < xs.len() implies reads_row(
                w,
                #[trigger] xs[i],
                mark_read(names[i]),
            ) by {
                assert(each(all)->List_0[i] == all[i].formal());
                assert(says_term(all[i].formal(), xs[i]));
                assert(is_marked_term(all[i].formal(), value_column(fields[i].text@)));
            }
            lemma_reads_marked(w, names, xs);
        }
    }
}

// ---- the names of the counts ----
/// A decimal digit.
pub open spec fn digit(d: nat) -> char {
    ((48 + d) as u8) as char
}

/// A number in decimal digits.
pub open spec fn decimal(n: nat) -> Seq<char>
    decreases n,
{
    if n < 10 {
        seq![digit(n)]
    } else {
        decimal(n / 10).push(digit(n % 10))
    }
}

/// The column of the count with this number.
pub open spec fn count_name(n: int) -> Text {
    "sigma::count::"@ + decimal(n as nat)
}

/// The column of that count over the time frame of a grid.
pub open spec fn fixed_name(n: int) -> Text {
    count_name(n) + "::fixed"@
}

/// What the aggregates are.
pub open spec fn formals(aggs: Seq<Aggregate>) -> Seq<formal::Json> {
    aggs.map_values(|a: Aggregate| a.formal())
}

/// The texts of some names.
pub open spec fn texts_of(of: Seq<String>) -> Seq<Text> {
    of.map_values(|s: String| s@)
}

/// Whether the aggregate with number `n`, counted from 0, is the one of reading `i` at place `k`,
/// under its name.
pub open spec fn is_made(
    counts: Seq<Vec<Agg>>,
    aggs: Seq<formal::Json>,
    i: int,
    k: int,
    n: int,
) -> bool {
    &&& 0 <= i < counts.len()
    &&& 0 <= k < counts[i]@.len()
    &&& 0 <= n < aggs.len()
    &&& aggs[n] == aggregate_json(count_name(n + 1), counts[i]@[k])
}

/// Whether a name of reading `i` at place `k` is that of the aggregate made for it.
pub open spec fn is_at(
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    aggs: Seq<formal::Json>,
    i: int,
    k: int,
    n: int,
) -> bool {
    &&& is_made(counts, aggs, i, k, n)
    &&& names[i][k] == count_name(n + 1)
}

/// Whether reading `i` has a name at place `k`: that of the aggregate made for it.
pub open spec fn has_at(
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    aggs: Seq<formal::Json>,
    i: int,
    k: int,
) -> bool {
    exists|n: int| #[trigger] is_at(counts, names, aggs, i, k, n)
}

/// Whether the aggregate with number `n` is one of some reading.
pub open spec fn has_made(counts: Seq<Vec<Agg>>, aggs: Seq<formal::Json>, n: int) -> bool {
    exists|i: int, k: int| #[trigger] is_made(counts, aggs, i, k, n)
}

/// Whether the readings named so far have a name for each of their aggregates.
pub open spec fn all_named(
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    aggs: Seq<formal::Json>,
) -> bool {
    &&& names.len() <= counts.len()
    &&& forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).len() == counts[i]@.len()
    &&& forall|i: int, k: int|
        0 <= i < names.len() && 0 <= k < counts[i]@.len() ==> #[trigger] has_at(
            counts,
            names,
            aggs,
            i,
            k,
        )
}

/// Whether each reading has a name for each of its aggregates, and each aggregate made is one of
/// them.
pub open spec fn counted_as(
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    aggs: Seq<formal::Json>,
) -> bool {
    &&& names.len() == counts.len()
    &&& all_named(counts, names, aggs)
    &&& forall|n: int| 0 <= n < aggs.len() ==> #[trigger] has_made(counts, aggs, n)
}

/// Whether each aggregate so far is one of a reading before `top`.
pub open spec fn made_before(counts: Seq<Vec<Agg>>, aggs: Seq<formal::Json>, top: int) -> bool {
    forall|n: int| 0 <= n < aggs.len() ==> #[trigger] has_before(counts, aggs, top, n)
}

/// Whether the aggregate with number `n` is one of a reading before `top`.
pub open spec fn has_before(
    counts: Seq<Vec<Agg>>,
    aggs: Seq<formal::Json>,
    top: int,
    n: int,
) -> bool {
    exists|i: int, k: int| #[trigger] is_made(counts, aggs, i, k, n) && i < top
}

/// Whether the name at place `k` of the reading that is made now is that of its aggregate.
pub open spec fn has_here(
    counts: Seq<Vec<Agg>>,
    i: int,
    of: Seq<Text>,
    aggs: Seq<formal::Json>,
    k: int,
) -> bool {
    exists|n: int| #[trigger] is_made(counts, aggs, i, k, n) && of[k] == count_name(n + 1)
}

/// The names of the reading that is made now.
pub open spec fn named_here(
    counts: Seq<Vec<Agg>>,
    i: int,
    of: Seq<Text>,
    aggs: Seq<formal::Json>,
) -> bool {
    &&& of.len() <= counts[i]@.len()
    &&& forall|k: int| 0 <= k < of.len() ==> #[trigger] has_here(counts, i, of, aggs, k)
}

/// One aggregate more.
pub proof fn lemma_named_one(
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    i: int,
    k: int,
    of: Seq<Text>,
    aggs: Seq<formal::Json>,
)
    requires
        i == names.len(),
        0 <= i < counts.len(),
        k == of.len(),
        k < counts[i]@.len(),
        all_named(counts, names, aggs),
        made_before(counts, aggs, i + 1),
        named_here(counts, i, of, aggs),
    ensures
        ({
            let more = aggs.push(aggregate_json(count_name(aggs.len() + 1int), counts[i]@[k]));
            &&& all_named(counts, names, more)
            &&& made_before(counts, more, i + 1)
            &&& named_here(counts, i, of.push(count_name(aggs.len() + 1int)), more)
        }),
{
    let more = aggs.push(aggregate_json(count_name(aggs.len() + 1int), counts[i]@[k]));
    let made = of.push(count_name(aggs.len() + 1int));
    assert(is_made(counts, more, i, k, aggs.len() as int));
    assert forall|a: int, b: int, n: int| #[trigger] is_made(counts, aggs, a, b, n) implies is_made(
        counts,
        more,
        a,
        b,
        n,
    ) by {
        assert(more[n] == aggs[n]);
    }
    assert forall|a: int, b: int|
        0 <= a < names.len() && 0 <= b < counts[a]@.len() implies #[trigger] has_at(
        counts,
        names,
        more,
        a,
        b,
    ) by {
        assert(has_at(counts, names, aggs, a, b));
        let n = choose|n: int| #[trigger] is_at(counts, names, aggs, a, b, n);
        assert(is_made(counts, aggs, a, b, n));
        assert(is_at(counts, names, more, a, b, n));
    }
    assert forall|n: int| 0 <= n < more.len() implies #[trigger] has_before(
        counts,
        more,
        i + 1,
        n,
    ) by {
        if n < aggs.len() {
            assert(has_before(counts, aggs, i + 1, n));
            let (a, b) = choose|a: int, b: int| #[trigger]
                is_made(counts, aggs, a, b, n) && a < i + 1;
            assert(is_made(counts, more, a, b, n));
        } else {
            assert(is_made(counts, more, i, k, n));
        }
    }
    assert forall|b: int| 0 <= b < made.len() implies #[trigger] has_here(
        counts,
        i,
        made,
        more,
        b,
    ) by {
        if b < of.len() {
            assert(has_here(counts, i, of, aggs, b));
            let n = choose|n: int| #[trigger]
                is_made(counts, aggs, i, b, n) && of[b] == count_name(n + 1);
            assert(is_made(counts, more, i, b, n));
            assert(made[b] == of[b]);
        } else {
            assert(is_made(counts, more, i, b, aggs.len() as int));
        }
    }
}

/// One reading more.
pub proof fn lemma_named_reading(
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    of: Seq<Text>,
    aggs: Seq<formal::Json>,
)
    requires
        names.len() < counts.len(),
        of.len() == counts[names.len() as int]@.len(),
        all_named(counts, names, aggs),
        named_here(counts, names.len() as int, of, aggs),
    ensures
        all_named(counts, names.push(of), aggs),
{
    let more = names.push(of);
    let last = names.len() as int;
    assert forall|a: int, b: int|
        0 <= a < more.len() && 0 <= b < counts[a]@.len() implies #[trigger] has_at(
        counts,
        more,
        aggs,
        a,
        b,
    ) by {
        if a < last {
            assert(has_at(counts, names, aggs, a, b));
            let n = choose|n: int| #[trigger] is_at(counts, names, aggs, a, b, n);
            assert(more[a] == names[a]);
            assert(is_at(counts, more, aggs, a, b, n));
        } else {
            assert(has_here(counts, last, of, aggs, b));
            let n = choose|n: int| #[trigger]
                is_made(counts, aggs, last, b, n) && of[b] == count_name(n + 1);
            assert(more[a] == of);
            assert(is_at(counts, more, aggs, a, b, n));
        }
    }
    assert forall|a: int| 0 <= a < more.len() implies (#[trigger] more[a]).len()
        == counts[a]@.len() by {
        if a < last {
            assert(more[a] == names[a]);
        }
    }
}

/// What is made before one reading is made before the next.
pub proof fn lemma_made_later(counts: Seq<Vec<Agg>>, aggs: Seq<formal::Json>, top: int)
    requires
        made_before(counts, aggs, top),
    ensures
        made_before(counts, aggs, top + 1),
{
    assert forall|n: int| 0 <= n < aggs.len() implies #[trigger] has_before(
        counts,
        aggs,
        top + 1,
        n,
    ) by {
        assert(has_before(counts, aggs, top, n));
        let (a, b) = choose|a: int, b: int| #[trigger] is_made(counts, aggs, a, b, n) && a < top;
        assert(is_made(counts, aggs, a, b, n) && a < top + 1);
    }
}

/// All of them.
pub proof fn lemma_named_all(counts: Seq<Vec<Agg>>, names: Seq<Seq<Text>>, aggs: Seq<formal::Json>)
    requires
        names.len() == counts.len(),
        all_named(counts, names, aggs),
        made_before(counts, aggs, names.len() as int),
    ensures
        counted_as(counts, names, aggs),
{
    assert forall|n: int| 0 <= n < aggs.len() implies #[trigger] has_made(counts, aggs, n) by {
        assert(has_before(counts, aggs, names.len() as int, n));
        let (a, b) = choose|a: int, b: int| #[trigger]
            is_made(counts, aggs, a, b, n) && a < names.len();
        assert(is_made(counts, aggs, a, b, n));
    }
}

} // verus!
