//! What `RGX_EXTRACT` takes, and that the `map` of `extracted` gives it.
//!
//! What is proved: a call that takes a group of a pattern's first match has the value
//! that `results` says, and a `map` of such columns gives the rows that it says.
//!
//! Only ghost code: a normal build has none of it.
use opentide_exabeam::statements::{Selected, Shows};
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table, Tuple, as_map};
use opentide_semantics::form;
use opentide_semantics::formed::admits;
use opentide_semantics::function::{call, captured, group_of, numbered_group, present};
use opentide_semantics::json::{self as formal, as_text};
use opentide_semantics::meaning::{World, visible};
use opentide_semantics::module as means;
use opentide_semantics::module::CaptureGroup;
use opentide_semantics::text::{Asks as Matches, Match, decimal, regex_matches};
use opentide_semantics::value::{
    Record, Text, Value, column, in_order, lemma_one_is_settled, listed, one, over,
};
use opentide_semantics::words::{Case, Dialect, NoMatch};
use vstd::prelude::*;

use super::column::{Column, lemma_raw, raw};
use super::given::{
    How, May, all_in_order, given, is_below, is_read, knows, lemma_given_step, lemma_part_is_below,
    lowers, row_alone, rows_of, setting, steps, then,
};
use super::meaning::{self, Asked, Named, body, field_of, pattern_of, value_of};
use super::place::Lower;
use super::results::{self, Known, Row, Setting, asked, asked_names, picks_second};
use crate::form::Term;
use crate::form::Value as _;
use crate::made::nodes::{is_node, lemma_map_says, pairs_say};
use crate::made::{
    Reads as _, call_json, each, each_pair, lemma_absent, lemma_there, pair, put_in, says_function,
    says_plan, says_term,
};
use crate::told::applied::{
    lemma_column_there, lemma_over_in_order, lemma_over_map, lemma_staying_less,
};
use crate::told::many::is_call;
use crate::told::rows::{lemma_map_tells, set_on, within};
use crate::told::{alike, answer, gives, lemma_each, second, worth};

verus! {

// ---- What an extraction takes
/// What a term that reads a column has, before one value in a list is that value.
pub open spec fn raw_read(e: Env, row: Record, of: Named) -> Value {
    super::column::raw(e, of, row)
}

/// The case that a pattern ignores.
pub open spec fn case_of(folds: bool) -> Case {
    if folds {
        Case::Simple
    } else {
        Case::Exact
    }
}

/// A pattern as RE2 is given it, and the case that it ignores.
pub open spec fn cased(pattern: Text) -> (Text, Case) {
    if meaning::starts(pattern, "(?i)"@) {
        (pattern.skip(4), Case::Simple)
    } else {
        (pattern, Case::Exact)
    }
}

/// Which group of a match is taken.
pub open spec fn group_at(e: Env, pattern: Text) -> nat {
    if results::group_count(pattern) > 0 && picks_second(e, "extract_group"@) {
        1
    } else {
        0
    }
}

/// A group of the first match in a text; nothing where there is none, or where the
/// match has no such group.
pub open spec fn first_group(pattern: Text, case: Case, group: nat, s: Text) -> Value {
    match regex_matches(Dialect::Re2, pattern, Seq::empty(), case, Matches::First, s) {
        Some(found) => if found.len() > 0 {
            match numbered_group(found[0], group) {
                Some(t) => Value::Str(t),
                None => Value::Missing,
            }
        } else {
            Value::Missing
        },
        None => Value::Missing,
    }
}

/// The same of the text of a value.
pub open spec fn of_text(pattern: Text, case: Case, group: nat, v: Value) -> Value {
    match as_text(v) {
        Some(s) => first_group(pattern, case, group, s),
        None => Value::Missing,
    }
}

/// The same of each element of a list, those that give something in one list.
pub open spec fn captured_of(pattern: Text, case: Case, group: nat, v: Value) -> Value {
    match one(v) {
        Value::List(items) => Value::List(
            present(
                items.map_values(|v: Value| listed(of_text(pattern, case, group, v))).flatten(),
            ),
        ),
        v => of_text(pattern, case, group, v),
    }
}

/// What a written pattern takes of a value.
pub open spec fn captured_by(e: Env, pattern: Text, v: Value) -> Value {
    let (of, case) = cased(pattern);
    captured_of(of, case, group_at(e, of), v)
}

/// What an extraction takes of a field's value, and an empty text where RE2 takes no
/// pattern of it.
pub open spec fn field_takes(e: Env, written: Text, v: Value) -> Value {
    match pattern_of(row_alone(e, Seq::empty()), body(written)) {
        Some(pattern) => captured_by(e, pattern, v),
        None => Value::Str(Seq::empty()),
    }
}

/// What Exabeam answers for an extraction from the raw log.
pub open spec fn raw_log_takes(e: Env, row: Record, written: Text) -> Value {
    answer(e, "RGX_EXTRACT"@, seq![Value::Map(visible(row)), Value::Str(body(written))])
}

/// Whether the first match in a text captures the group where any match does.
pub open spec fn first_has_group(pattern: Text, case: Case, s: Text) -> bool {
    regex_matches(Dialect::Re2, pattern, Seq::empty(), case, Matches::First, s) matches Some(found)
        ==> captured(found, CaptureGroup::Number(1)).len() > 0 ==> numbered_group(found[0], 1)
        is Some
}

/// What the lemmas on a whole search still ask of an extraction. Nothing in this module
/// needs it: each row gets what `results` says, whatever holds here.
pub open spec fn takes_plainly(q: Asked, of: Selected) -> bool {
    match of.shows {
        Shows::Extract(None, written) => one(raw_log_takes(q.env, q.row, written@))
            == raw_log_takes(q.env, q.row, written@),
        Shows::Extract(Some(_), written) => picks_second(q.env, "extract_group"@) ==> (
        results::extracting(q, written@) matches Some((pattern, case)) ==> forall|s: Text| #[trigger]
            first_has_group(pattern, case, s)),
        _ => true,
    }
}

/// What the extractions make of the rows.
pub open spec fn extracts_to(k: Known, columns: Seq<Selected>) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>| results::is_widened(s, k, columns, before, out)
}

// ---- The value of a term
/// A read of a column has its value.
pub proof fn lemma_term_reads(w: World, s: Scope, of: Column, read: Term)
    requires
        forall|w: World, at: Scope| #[trigger]
            worth(w, read, at, raw(w.env, of.means(), at.row)),
    ensures
        worth(w, read, s, raw_read(w.env, s.row, of.means())),
        one(raw_read(w.env, s.row, of.means())) == value_of(row_alone(w.env, s.row), of.means()),
{
    assert(worth(w, read, s, raw(w.env, of.means(), s.row)));
    lemma_raw(row_alone(w.env, s.row), of.means());
}

/// The function that [`capture`] writes.
pub open spec fn takes_first_match(pattern: Text, case: Case, group: nat) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(Dialect::Re2),
        case: means::Choice::Set(case),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(group)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(false),
        max: None,
    }
}

/// Whether a value writes that call.
pub open spec fn writes_first_match(j: formal::Json, pattern: Text, case: Text, group: int) -> bool {
    &&& opentide_semantics::canonical::get(j, "call"@) == Some(formal::Json::Str("capture"@))
    &&& opentide_semantics::canonical::get(j, "pattern"@) == Some(formal::Json::Str(pattern))
    &&& opentide_semantics::canonical::get(j, "dialect"@) == Some(formal::Json::Str("re2"@))
    &&& opentide_semantics::canonical::get(j, "case"@) == Some(formal::Json::Str(case))
    &&& opentide_semantics::canonical::get(j, "group"@) == Some(formal::Json::Int(group))
    &&& opentide_semantics::canonical::get(j, "all"@) is None
    &&& opentide_semantics::canonical::get(j, "flags"@) is None
    &&& opentide_semantics::canonical::get(j, "no_match"@) is None
    &&& opentide_semantics::canonical::get(j, "max"@) is None
}

/// What [`capture`] writes, one option after the other, is such a call.
pub proof fn lemma_written(
    parts: Seq<formal::Json>,
    given: Seq<Term>,
    pattern: Text,
    case: Text,
    group: int,
)
    requires
        parts.len() == 6,
        parts[0] == call_json("capture"@, each(given)),
        put_in(parts[0], "pattern"@, formal::Json::Str(pattern), parts[1]),
        put_in(parts[1], "dialect"@, formal::Json::Str("re2"@), parts[2]),
        put_in(parts[2], "case"@, formal::Json::Str(case), parts[3]),
        put_in(parts[3], "group"@, formal::Json::Int(group), parts[4]),
        put_in(parts[4], "lists"@, formal::Json::Str("each"@), parts[5]),
    ensures
        is_call(parts[5], "capture"@, given, true),
        writes_first_match(parts[5], pattern, case, group),
{
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("pattern");
    reveal_strlit("dialect");
    reveal_strlit("case");
    reveal_strlit("group");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("flags");
    reveal_strlit("all");
    reveal_strlit("no_match");
    reveal_strlit("max");
    let all = parts[0]->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
}

/// It is read as it.
pub proof fn lemma_read_capture(
    j: formal::Json,
    pattern: Text,
    folds: bool,
    group: nat,
    f: means::Function,
)
    requires
        writes_first_match(
            j,
            pattern,
            if folds {
                "simple"@
            } else {
                "exact"@
            },
            group as int,
        ),
        says_function(j, f),
    ensures
        f == takes_first_match(pattern, case_of(folds), group),
{
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("pattern");
    reveal_strlit("dialect");
    reveal_strlit("case");
    reveal_strlit("all");
    reveal_strlit("flags");
    reveal_strlit("group");
    reveal_strlit("no_match");
    reveal_strlit("max");
    reveal_strlit("re2");
    reveal_strlit("exact");
    reveal_strlit("simple");
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::capture_form);
    Dialect::Re2.lemma_reads();
    Case::Exact.lemma_reads();
    Case::Simple.lemma_reads();
}

/// The function's own value, of one that is neither missing nor a list.
pub proof fn lemma_function_takes(
    e: Env,
    pattern: Text,
    case: Case,
    group: nat,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args.len() == 1,
        one(args[0]) == args[0],
        !(args[0] is Missing) && !(args[0] is List),
    ensures
        opentide_semantics::function::function(
            e,
            takes_first_match(pattern, case, group),
            args,
            inner,
        ) == Ok::<Value, Stop>(of_text(pattern, case, group, args[0])),
{
    reveal(opentide_semantics::function::function);
    assert(as_text(args[0]) is Some);
}

/// The text of a value is that of the one value in it.
pub proof fn lemma_as_text_of_one(v: Value)
    ensures
        as_text(one(v)) == as_text(v),
        one(v) is Missing || one(v) is List ==> as_text(v) is None,
{
    lemma_one_is_settled(v);
}

/// What the call gives of a value, or of each element of a list.
pub proof fn lemma_capture_gives(e: Env, pattern: Text, case: Case, group: nat, u: Value)
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, takes_first_match(pattern, case, group), seq![u], true, inner) == Ok::<
                Value,
                Stop,
            >(captured_of(pattern, case, group, u)),
{
    reveal(call);
    lemma_one_is_settled(u);
    let f = takes_first_match(pattern, case, group);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, seq![u], true, inner) == Ok::<Value, Stop>(
            captured_of(pattern, case, group, u),
        ) by {
        let args = seq![u].map_values(|v: Value| one(v));
        assert(args =~= seq![one(u)]);
        let v = one(u);
        assert(args[0] == v);
        if v is Missing {
            assert(opentide_semantics::function::some_missing(args));
            lemma_as_text_of_one(v);
        } else if v is List {
            assert(opentide_semantics::function::some_list(args, 0));
            assert(!opentide_semantics::function::some_missing(args));
            assert(!opentide_semantics::function::some_list(args, 1));
            let items = v->List_0;
            let each_of = |i: int|
                if one(items[i]) is Missing || one(items[i]) is List {
                    Ok::<Value, Stop>(Value::Missing)
                } else {
                    opentide_semantics::function::function(
                        e,
                        f,
                        args.update(0, one(items[i])),
                        inner,
                    )
                };
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] each_of(i) == Ok::<
                Value,
                Stop,
            >(of_text(pattern, case, group, items[i])) by {
                lemma_one_is_settled(items[i]);
                lemma_as_text_of_one(items[i]);
                if !(one(items[i]) is Missing || one(items[i]) is List) {
                    lemma_function_takes(
                        e,
                        pattern,
                        case,
                        group,
                        args.update(0, one(items[i])),
                        inner,
                    );
                }
            }
            lemma_each(items.len(), each_of);
            let found = opentide_semantics::env::each(items.len(), each_of)->Ok_0;
            assert forall|i: int| 0 <= i < items.len() implies found[i] == of_text(
                pattern,
                case,
                group,
                items[i],
            ) by {
                assert(each_of(i) == Ok::<Value, Stop>(found[i]));
            }
            assert(found.map_values(|v: Value| listed(v)) =~= items.map_values(
                |v: Value| listed(of_text(pattern, case, group, v)),
            ));
        } else {
            assert(!opentide_semantics::function::some_missing(args));
            assert(!opentide_semantics::function::some_list(args, 0));
            lemma_function_takes(e, pattern, case, group, args, inner);
        }
    }
}

// ---- What `results` says of it
/// The first match's group is what `results` takes from a text.
pub proof fn lemma_first_taken(q: Asked, pattern: Text, case: Case, s: Text)
    ensures
        first_group(pattern, case, group_at(q.env, pattern), s) == results::taken_from(
            q,
            pattern,
            case,
            s,
        ),
{
}

/// What a function of a text gives is the same for two that give the same.
pub proof fn lemma_of_each(v: Value, f: spec_fn(Value) -> Value, g: spec_fn(Value) -> Value)
    requires
        forall|x: Value| #[trigger] f(x) == g(x),
    ensures
        results::of_each(v, f) == results::of_each(v, g),
{
    assert(f =~= g);
}

/// One value of what the call gives is what `results::of_each` gives.
pub proof fn lemma_one_captured(pattern: Text, case: Case, group: nat, v: Value)
    ensures
        one(captured_of(pattern, case, group, v)) == results::of_each(
            v,
            |x: Value| of_text(pattern, case, group, x),
        ),
{
    let f = |x: Value| of_text(pattern, case, group, x);
    lemma_one_is_settled(v);
    match one(v) {
        Value::List(items) => {
            assert(items.map_values(|x: Value| listed(of_text(pattern, case, group, x)))
                =~= items.map_values(|x: Value| listed(f(x))));
        },
        x => {
            assert(f(x) == of_text(pattern, case, group, x));
        },
    }
}

/// What a field's extraction takes is what `results` says.
pub proof fn lemma_field_extracts(q: Asked, field: String, written: Text, u: Value)
    requires
        results::extracts(written),
        one(u) == value_of(q, field_of(q, field@)),
    ensures
        one(field_takes(q.env, written, u)) == results::extracted(q, Some(field), written),
{
    let of = body(written);
    assert(pattern_of(row_alone(q.env, Seq::empty()), of) == pattern_of(q, of));
    let written_as = pattern_of(q, of)->0;
    assert(pattern_of(q, of) is Some);
    let (pattern, case) = cased(written_as);
    assert(results::extracting(q, written) == Some((pattern, case)));
    let group = group_at(q.env, pattern);
    let v = value_of(q, field_of(q, field@));
    lemma_one_is_settled(u);
    assert(captured_of(pattern, case, group, u) == captured_of(pattern, case, group, v));
    let taken = |x: Value|
        match as_text(x) {
            Some(s) => results::taken_from(q, pattern, case, s),
            None => Value::Missing,
        };
    let mine = |x: Value| of_text(pattern, case, group, x);
    assert forall|x: Value| #[trigger] mine(x) == taken(x) by {
        if let Some(s) = as_text(x) {
            lemma_first_taken(q, pattern, case, s);
        }
    }
    lemma_of_each(v, mine, taken);
    lemma_one_captured(pattern, case, group, v);
    assert(results::extracted(q, Some(field), written) == results::of_each(v, taken));
}

// ---- The columns that are set
/// The name that a `map` sets for a column.
pub open spec fn set_name(columns: Seq<Selected>, j: int) -> Text {
    match columns[j].alias {
        Some(alias) => alias@,
        None => seq!['$', 'f'] + decimal(j as nat),
    }
}

/// What the column that `AS` names is to hold.
pub open spec fn wanted(q: Asked, columns: Seq<Selected>, j: int) -> Value {
    match (columns[j].alias, columns[j].shows) {
        (Some(alias), Shows::Extract(field, written)) => results::beside_star(
            q,
            columns,
            alias@,
            results::extracted(q, field, written@),
        ),
        _ => Value::Missing,
    }
}

/// Whether a term is one that a `map` may set for a column: it has a value wherever
/// it is read, and the one that `results` says.
pub open spec fn sets_column(of: Lower<'_, '_>, columns: Seq<Selected>, j: int, set: Term) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.on_row(q, w, s) ==> exists|x: Value| #[trigger]
            worth(w, set, s, x) && ((columns[j].alias is Some && (
            columns[j].shows matches Shows::Extract(_, written) && results::extracts(written@)))
                ==> one(x) == wanted(q, columns, j))
}

/// Whether these set the extractions among the first `n` columns, `src` saying which
/// column each is for.
pub open spec fn sets_all(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    src: Seq<int>,
    set: Seq<(String, Term)>,
    n: int,
) -> bool {
    &&& src.len() == set.len()
    &&& forall|p: int|
        0 <= p < src.len() ==> {
            &&& 0 <= #[trigger] src[p] < n
            &&& columns[src[p]].shows is Extract
            &&& set[p].0@ == set_name(columns, src[p])
            &&& sets_column(of, columns, src[p], set[p].1)
        }
    &&& forall|p: int, r: int| 0 <= p < r < src.len() ==> #[trigger] src[p] < #[trigger] src[r]
    &&& forall|j: int|
        0 <= j < n && (#[trigger] columns[j]).shows is Extract ==> src.contains(j)
}

/// A column that is no extraction is set by none.
pub proof fn lemma_sets_none(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    src: Seq<int>,
    set: Seq<(String, Term)>,
    n: int,
)
    requires
        sets_all(of, columns, src, set, n),
        0 <= n < columns.len(),
        !(columns[n].shows is Extract),
    ensures
        sets_all(of, columns, src, set, n + 1),
{
}

/// One more column set.
pub proof fn lemma_sets_one(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    src: Seq<int>,
    set: Seq<(String, Term)>,
    n: int,
    one_more: (String, Term),
)
    requires
        sets_all(of, columns, src, set, n),
        0 <= n < columns.len(),
        columns[n].shows is Extract,
        one_more.0@ == set_name(columns, n),
        sets_column(of, columns, n, one_more.1),
    ensures
        sets_all(of, columns, src.push(n), set.push(one_more), n + 1),
{
    let (more, all) = (src.push(n), set.push(one_more));
    assert forall|p: int| 0 <= p < more.len() implies {
        &&& 0 <= #[trigger] more[p] < n + 1
        &&& columns[more[p]].shows is Extract
        &&& all[p].0@ == set_name(columns, more[p])
        &&& sets_column(of, columns, more[p], all[p].1)
    } by {
        if p < src.len() {
            assert(more[p] == src[p]);
            assert(all[p] == set[p]);
        }
    }
    assert forall|p: int, r: int| 0 <= p < r < more.len() implies #[trigger] more[p]
        < #[trigger] more[r] by {
        assert(more[p] == src[p]);
        if r < src.len() {
            assert(more[r] == src[r]);
        }
    }
    assert forall|j: int| 0 <= j < n + 1 && (#[trigger] columns[j]).shows is Extract implies
        more.contains(j) by {
        if j < n {
            assert(src.contains(j));
            let p = choose|p: int| 0 <= p < src.len() && src[p] == j;
            assert(more[p] == j);
        } else {
            assert(more[src.len() as int] == j);
        }
    }
}

/// A term at its place has the same value.
pub proof fn lemma_placed(w: World, of: Term, placed: Term, s: Scope, v: Value)
    requires
        worth(w, of, s, v),
        forall|x: means::Term| #[trigger]
            says_term(placed.formal(), x) ==> says_term(of.formal(), x),
    ensures
        worth(w, placed, s, v),
{
    assert forall|x: means::Term| #[trigger] says_term(placed.formal(), x) implies gives(
        w,
        x,
        s,
        v,
    ) by {
        assert(says_term(of.formal(), x));
    }
}

/// The term that the loop makes for an extraction is one that may be set.
pub proof fn lemma_sets_column(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    j: int,
    read: Option<Column>,
    own: Term,
    value: Term,
    placed: Term,
)
    requires
        0 <= j < columns.len(),
        columns[j].shows matches Shows::Extract(field, written) && match (field, read) {
            (Some(field), Some(column)) => {
                &&& forall|q: Asked|
                    q.shown == super::column::names_of(of.shown.names@) && q.closed
                        == of.shown.closed && q.before == super::column::before_of(of.shown.before) ==> column.means() == #[trigger] field_of(q, field@)
                &&& forall|w: World, s: Scope| #[trigger]
                    worth(
                        w,
                        own,
                        s,
                        field_takes(w.env, written@, value_of(row_alone(w.env, s.row), column.means())),
                    )
            },
            (None, None) => forall|w: World, s: Scope|
                admits(w.module, w.env) ==> #[trigger] worth(
                    w,
                    own,
                    s,
                    raw_log_takes(w.env, s.row, written@),
                ),
            _ => false,
        },
        match columns[j].alias {
            Some(alias) => forall|q: Asked, w: World, s: Scope, x: Value|
                #![trigger of.on_row(q, w, s), worth(w, own, s, x)]
                of.on_row(q, w, s) && worth(w, own, s, x) ==> exists|y: Value| #[trigger]
                    worth(w, value, s, y) && one(y) == (if results::shows_all(columns) {
                        results::kept_beside(q, alias@, one(x))
                    } else {
                        one(x)
                    }),
            None => value == own,
        },
        forall|x: means::Term| #[trigger]
            says_term(placed.formal(), x) ==> says_term(value.formal(), x),
    ensures
        sets_column(of, columns, j, placed),
{
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.on_row(q, w, s) implies exists|
        x: Value,
    | #[trigger]
        worth(w, placed, s, x) && ((columns[j].alias is Some && (
        columns[j].shows matches Shows::Extract(_, written) && results::extracts(written@)))
            ==> one(x) == wanted(q, columns, j)) by {
        let (field, written) = match columns[j].shows {
            Shows::Extract(field, written) => (field, written),
            _ => arbitrary(),
        };
        let x = match read {
            Some(column) => field_takes(
                w.env,
                written@,
                value_of(row_alone(w.env, s.row), column.means()),
            ),
            None => raw_log_takes(w.env, s.row, written@),
        };
        assert(worth(w, own, s, x));
        if results::extracts(written@) {
            match read {
                Some(column) => {
                    let name = field->0;
                    assert(column.means() == field_of(q, name@));
                    let u = value_of(row_alone(w.env, s.row), column.means());
                    assert(u == value_of(q, column.means()));
                    lemma_value_settled(q, column.means());
                    lemma_field_extracts(q, name, written@, u);
                },
                None => {
                    assert(x == raw_log_takes(q.env, q.row, written@));
                    assert(one(x) == results::extracted(q, field, written@));
                },
            }
        }
        match columns[j].alias {
            Some(alias) => {
                let y = choose|y: Value| #[trigger]
                    worth(w, value, s, y) && one(y) == (if results::shows_all(columns) {
                        results::kept_beside(q, alias@, one(x))
                    } else {
                        one(x)
                    });
                lemma_placed(w, value, placed, s, y);
            },
            None => {
                lemma_placed(w, value, placed, s, x);
            },
        }
    }
}

/// What a column of a row has is one value already.
pub proof fn lemma_value_settled(q: Asked, of: Named)
    ensures
        one(value_of(q, of)) == value_of(q, of),
{
    lemma_raw(q, of);
}

// ---- The node
/// With no extraction, the rows are as they were.
pub proof fn lemma_adds_no_column(
    j: formal::Json,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    columns: Seq<Selected>,
)
    requires
        given(j, how, by, may),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Extract),
    ensures
        given(j, how, Seq::empty(), then(may, extracts_to(k, columns))),
{
    let step = extracts_to(k, columns);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(j, p), is_read(how, w, at)]
        says_plan(j, p) && is_read(how, w, at) implies exists|q: means::Plan, below: Scope|
        says_plan(j, q) && is_below(how, w, at, how, w, below) && #[trigger] steps(
            (p, w, at),
            (q, w, below),
            by,
            Seq::empty(),
            setting(how, w, at),
            step,
        ) by {
        let s = setting(how, w, at);
        if let Ok(before) = opentide_semantics::meaning::table(w, p, at) {
            let (was, out) = (rows_of(w.env, by, before), rows_of(w.env, Seq::empty(), before));
            assert forall|i: int| 0 <= i < was.len() implies results::with_extracted(
                asked(s, k, was[i].row),
                columns,
                (#[trigger] out[i]).row,
            ) by {
                assert(out[i].row == was[i].row);
            }
            assert(step(s, was, out));
        }
        assert(steps((p, w, at), (p, w, at), by, Seq::empty(), s, step));
    }
    lemma_given_step(j, j, how, by, Seq::empty(), may, step);
}

/// The column of each name in a record of columns of different names.
pub proof fn lemma_each_set(of: Record)
    requires
        forall|p: int, r: int| 0 <= p < r < of.len() ==> (#[trigger] of[p]).0 != (#[trigger] of[r]).0,
    ensures
        forall|p: int|
            0 <= p < of.len() ==> as_map(of).contains_key((#[trigger] of[p]).0) && as_map(of)[of[p].0]
                == of[p].1,
        forall|name: Text| #[trigger]
            as_map(of).contains_key(name) ==> exists|p: int|
                0 <= p < of.len() && (#[trigger] of[p]).0 == name,
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|p: int, r: int| 0 <= p < r < rest.len() implies (#[trigger] rest[p]).0 != (
        #[trigger] rest[r]).0 by {
            assert(rest[p] == of[p] && rest[r] == of[r]);
        }
        lemma_each_set(rest);
        assert(as_map(of) == as_map(rest).insert(of.last().0, of.last().1));
        assert forall|p: int| 0 <= p < of.len() implies as_map(of).contains_key((#[trigger] of[p]).0)
            && as_map(of)[of[p].0] == of[p].1 by {
            if p < rest.len() {
                assert(rest[p] == of[p]);
                assert(of[p].0 != of[of.len() - 1].0);
            }
        }
        assert forall|name: Text| #[trigger] as_map(of).contains_key(name) implies exists|p: int|
            0 <= p < of.len() && (#[trigger] of[p]).0 == name by {
            if name == of.last().0 {
                assert(of[of.len() - 1].0 == name);
            } else {
                assert(as_map(rest).contains_key(name));
                let p = choose|p: int| 0 <= p < rest.len() && (#[trigger] rest[p]).0 == name;
                assert(of[p].0 == name);
            }
        }
    }
}

/// Two extractions set two names.
pub proof fn lemma_names_apart(k: Known, columns: Seq<Selected>, i: int, j: int)
    requires
        0 <= i < j < columns.len(),
        columns[i].shows is Extract,
        columns[j].shows is Extract,
        !results::clash(asked_names(results::with_names(k, columns)), columns),
        !results::has_own_name(asked_names(results::with_names(k, columns)), columns),
    ensures
        set_name(columns, i) != set_name(columns, j),
{
    let q = asked_names(results::with_names(k, columns));
    reveal_strlit("$");
    match (columns[i].alias, columns[j].alias) {
        (Some(a), Some(b)) => {
            if a@ == b@ {
                assert(results::name_of(q, columns, i) == Some(a@));
                assert(results::name_of(q, columns, j) == Some(b@));
                assert(results::field_at(q, columns[i]) is None);
                assert(results::name_twice(q, columns, i, j));
            }
        },
        (Some(a), None) => {
            if a@ == seq!['$', 'f'] + decimal(j as nat) {
                assert(results::name_of(q, columns, i) == Some(a@));
                assert(a@.take(1) =~= "$"@);
                assert(meaning::starts(a@, "$"@));
            }
        },
        (None, Some(b)) => {
            if b@ == seq!['$', 'f'] + decimal(i as nat) {
                assert(results::name_of(q, columns, j) == Some(b@));
                assert(b@.take(1) =~= "$"@);
                assert(meaning::starts(b@, "$"@));
            }
        },
        (None, None) => {
            let (a, b) = (seq!['$', 'f'] + decimal(i as nat), seq!['$', 'f'] + decimal(j as nat));
            if a == b {
                assert(a.skip(2) =~= decimal(i as nat));
                assert(b.skip(2) =~= decimal(j as nat));
                opentide_semantics::written::lemma_decimal(i as nat);
                opentide_semantics::written::lemma_decimal(j as nat);
            }
        },
    }
}

/// A name of the module's own for an extraction is hidden.
pub proof fn lemma_own_hidden(n: nat)
    ensures
        results::hidden(seq!['$', 'f'] + decimal(n)),
{
    reveal_strlit("$before");
    reveal_strlit("$before$time");
    reveal_strlit("$before$arrived");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    let name = seq!['$', 'f'] + decimal(n);
    assert(name[0] == '$' && name[1] == 'f');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && "$source"@[1] == 's');
    assert("$before"@[1] == 'b' && "$before$time"@[1] == 'b' && "$before$arrived"@[1] == 'b');
}

/// A row with the columns that the terms set is one with the extractions.
pub proof fn lemma_row_widened(
    q: Asked,
    k: Known,
    columns: Seq<Selected>,
    src: Seq<int>,
    pairs: Record,
    after: Record,
)
    requires
        in_order(q.row),
        after == over(q.row, pairs),
        src.len() == pairs.len(),
        forall|p: int|
            0 <= p < src.len() ==> {
                &&& 0 <= #[trigger] src[p] < columns.len()
                &&& columns[src[p]].shows is Extract
                &&& pairs[p].0 == set_name(columns, src[p])
                &&& columns[src[p]].alias is Some ==> one(pairs[p].1) == wanted(q, columns, src[p])
            },
        forall|p: int, r: int| 0 <= p < r < src.len() ==> #[trigger] src[p] < #[trigger] src[r],
        forall|j: int|
            0 <= j < columns.len() && (#[trigger] columns[j]).shows is Extract ==> src.contains(j),
        !results::clash(asked_names(results::with_names(k, columns)), columns),
        !results::has_own_name(asked_names(results::with_names(k, columns)), columns),
    ensures
        results::with_extracted(q, columns, after),
{
    assert forall|p: int, r: int| 0 <= p < r < pairs.len() implies (#[trigger] pairs[p]).0 != (
    #[trigger] pairs[r]).0 by {
        assert(src[p] < src[r]);
        lemma_names_apart(k, columns, src[p], src[r]);
    }
    lemma_each_set(pairs);
    lemma_over_map(q.row, pairs);
    lemma_over_in_order(q.row, pairs);
    assert forall|i: int| 0 <= i < columns.len() implies ((#[trigger] columns[i]).shows matches Shows::Extract(
        field,
        written,
    ) ==> (columns[i].alias matches Some(alias) ==> results::has(
        after,
        alias@,
        results::beside_star(q, columns, alias@, results::extracted(q, field, written@)),
    ))) by {
        if columns[i].shows is Extract && columns[i].alias is Some {
            let alias = columns[i].alias->0;
            assert(src.contains(i));
            let p = choose|p: int| 0 <= p < src.len() && src[p] == i;
            assert(pairs[p].0 == alias@);
            assert(as_map(pairs).contains_key(pairs[p].0));
            assert(as_map(after).contains_key(alias@));
            assert(as_map(after)[alias@] == pairs[p].1);
            lemma_column_there(after, alias@);
        }
    }
    assert forall|name: Text|
        !results::hidden(name) && !results::is_extracted(columns, name) implies #[trigger] results::same_at(
        after,
        q.row,
        name,
    ) by {
        if as_map(pairs).contains_key(name) {
            let p = choose|p: int| 0 <= p < pairs.len() && (#[trigger] pairs[p]).0 == name;
            let j = src[p];
            assert(0 <= j < columns.len());
            match columns[j].alias {
                Some(alias) => {
                    assert(results::is_extracted(columns, name));
                },
                None => {
                    lemma_own_hidden(j as nat);
                },
            }
        }
    }
}

/// The node that the loop's columns are set by is a `map` of them.
pub proof fn lemma_reads_map(
    node: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
)
    requires
        says_plan(node, p),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
    ensures
        p matches means::Plan::Map { input: q, set: made, keep, drop } && says_plan(input, *q)
            && keep is None && drop.names.len() == 0 && drop.like.len() == 0 && made.len()
            == set.len() && forall|i: int|
            0 <= i < set.len() ==> (#[trigger] made[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                made[i].1,
            ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("map");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    reveal_with_fuel(opentide_semantics::canonical::member, 4);
    let members = seq![
        ("node"@, formal::Json::Str("map"@)),
        ("input"@, input),
        ("set"@, each_pair(set)),
    ];
    assert(seq![("node"@, formal::Json::Str("map"@))] + seq![("input"@, input), ("set"@, each_pair(set))]
        =~= members);
    assert(members.drop_last() =~= seq![members[0], members[1]]);
    assert(members.drop_last().drop_last() =~= seq![members[0]]);
    assert(members.drop_last().drop_last().drop_last() =~= Seq::empty());
    let get = |key: Text| opentide_semantics::canonical::get(node, key);
    assert(get("node"@) == Some(formal::Json::Str("map"@)));
    assert(get("input"@) == Some(input));
    assert(get("set"@) == Some(each_pair(set)));
    assert(get("keep"@) is None);
    assert(get("keep_like"@) is None);
    assert(get("drop"@) is None);
    assert(get("drop_like"@) is None);
    lemma_map_says(node, p);
    if let means::Plan::Map { set: made, .. } = p {
        let all = each_pair(set)->List_0;
        assert(pairs_say(each_pair(set), made));
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] made[i]).0 == set[i].0@
            && says_term(set[i].1.formal(), made[i].1) by {
            assert(all[i] == pair(set[i]));
            let two = all[i]->List_0;
            assert(two =~= seq![formal::Json::Str(set[i].0@), set[i].1.formal()]);
        }
    }
}

/// What a row is asked by where it is read is what a term is asked by.
pub proof fn lemma_fits_there(
    of: Lower<'_, '_>,
    k: Known,
    how: How,
    w: World,
    at: Scope,
    row: Record,
)
    requires
        is_read(how, w, at),
        knows(*of.shown, k),
        lowers(of, how),
    ensures
        of.on_row(asked(setting(how, w, at), k, row), w, Scope { row, ..at }),
{
}

/// A term gives the same wherever it reads the same.
pub proof fn lemma_gives_there(w: World, x: means::Term, s: Scope, here: Scope, v: Value)
    requires
        gives(w, x, s, v),
        s.row == here.row && s.of == here.of && s.params == here.params && s.elements
            == here.elements,
    ensures
        gives(w, x, here, v),
{
    reveal(gives);
    assert forall|there: Scope| #[trigger] alike(there, here) implies (
    opentide_semantics::meaning::term(w, x, there) matches Ok(u) && u == v) by {
        assert(alike(there, s));
    }
}

/// The same of one plan and one place.
pub proof fn lemma_map_steps(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    src: Seq<int>,
    set: Seq<(String, Term)>,
    input: formal::Json,
    node: formal::Json,
    how: How,
    by: Seq<Named>,
    p: means::Plan,
    w: World,
    at: Scope,
)
    requires
        says_plan(node, p),
        is_read(how, w, at),
        knows(*of.shown, k),
        lowers(of, how),
        forall|i: int|
            0 <= i < columns.len() ==> ((#[trigger] columns[i]).shows matches Shows::Extract(
                _,
                written,
            ) ==> results::extracts(written@)),
        !results::clash(asked_names(results::with_names(k, columns)), columns),
        !results::has_own_name(asked_names(results::with_names(k, columns)), columns),
        sets_all(of, columns, src, set, columns.len() as int),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
    ensures
        p matches means::Plan::Map { input: q, .. } && says_plan(input, *q) && steps(
            (p, w, at),
            (*q, w, at.part(0)),
            by,
            Seq::empty(),
            setting(how, w, at),
            extracts_to(k, columns),
        ),
{
    lemma_reads_map(node, input, set, p);
    if let means::Plan::Map { input: q, set: made, keep, drop } = p {
        let s = setting(how, w, at);
        let asked_at = |row: Record| asked(s, k, row);
        let place = |row: Record| Scope { row, ..at };
        let chosen = |i: int, row: Record|
            choose|x: Value| #[trigger]
                worth(w, set[i].1, place(row), x) && ((columns[src[i]].alias is Some && (
                columns[src[i]].shows matches Shows::Extract(_, written) && results::extracts(
                    written@,
                ))) ==> one(x) == wanted(asked_at(row), columns, src[i]));
        let values = |row: Record| Seq::new(set.len(), |i: int| chosen(i, row));
        assert forall|i: int, row: Record| 0 <= i < set.len() implies {
            let x = #[trigger] chosen(i, row);
            &&& worth(w, set[i].1, place(row), x)
            &&& (columns[src[i]].alias is Some && (
            columns[src[i]].shows matches Shows::Extract(_, written) && results::extracts(written@)))
                ==> one(x) == wanted(asked_at(row), columns, src[i])
        } by {
            assert(0 <= src[i] < columns.len());
            assert(sets_column(of, columns, src[i], set[i].1));
            lemma_fits_there(of, k, how, w, at, row);
            assert(of.on_row(asked_at(row), w, place(row)));
        }
        assert forall|here: Scope, i: int| within(here, at) && 0 <= i < made.len() implies #[trigger] gives(
            w,
            made[i].1,
            here,
            values(here.row)[i],
        ) by {
            let x = chosen(i, here.row);
            assert(worth(w, set[i].1, place(here.row), x));
            assert(says_term(set[i].1.formal(), made[i].1));
            lemma_gives_there(w, made[i].1, place(here.row), here, x);
        }
        lemma_map_tells(w, p, at, values);
        if let Ok(before) = opentide_semantics::meaning::table(w, *q, at.part(0)) {
            if all_in_order(before) {
                let after = before.map_values(
                    |t: Tuple| Tuple { row: set_on(t.row, made, keep, drop, values(t.row)), ..t },
                );
                assert(opentide_semantics::meaning::table(w, p, at) == Ok::<Table, Stop>(after));
                let (was, out) = (rows_of(w.env, by, before), rows_of(w.env, Seq::empty(), after));
                assert forall|n: int| 0 <= n < before.len() implies in_order(
                    (#[trigger] after[n]).row,
                ) && results::with_extracted(asked(s, k, was[n].row), columns, out[n].row) by {
                    let row = before[n].row;
                    let pairs = Seq::new(made.len(), |i: int| (made[i].0, values(row)[i]));
                    lemma_staying_less(row, drop, drop);
                    assert(after[n].row =~= over(row, pairs));
                    lemma_over_in_order(row, pairs);
                    assert forall|i: int| 0 <= i < src.len() implies {
                        &&& 0 <= #[trigger] src[i] < columns.len()
                        &&& columns[src[i]].shows is Extract
                        &&& pairs[i].0 == set_name(columns, src[i])
                        &&& columns[src[i]].alias is Some ==> one(pairs[i].1) == wanted(
                            asked_at(row),
                            columns,
                            src[i],
                        )
                    } by {
                        assert(0 <= src[i] < columns.len());
                        assert(made[i].0 == set[i].0@);
                        let x = chosen(i, row);
                    }
                    lemma_row_widened(asked_at(row), k, columns, src, pairs, after[n].row);
                }
                assert forall|n: int| 0 <= n < out.len() implies (#[trigger] out[n]).row
                    == after[n].row by {}
                assert(extracts_to(k, columns)(s, was, out));
            }
        }
    }
}

/// A `map` that sets these gives the rows with the extractions.
pub proof fn lemma_widens(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    src: Seq<int>,
    set: Seq<(String, Term)>,
    input: formal::Json,
    node: formal::Json,
    how: How,
    by: Seq<Named>,
    may: May,
)
    requires
        given(input, how, by, may),
        knows(*of.shown, k),
        lowers(of, how),
        forall|i: int|
            0 <= i < columns.len() ==> ((#[trigger] columns[i]).shows matches Shows::Extract(
                _,
                written,
            ) ==> results::extracts(written@)),
        !results::clash(asked_names(results::with_names(k, columns)), columns),
        !results::has_own_name(asked_names(results::with_names(k, columns)), columns),
        sets_all(of, columns, src, set, columns.len() as int),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
    ensures
        given(node, how, Seq::empty(), then(may, extracts_to(k, columns))),
{
    let step = extracts_to(k, columns);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(node, p), is_read(how, w, at)]
        says_plan(node, p) && is_read(how, w, at) implies exists|q: means::Plan, below: Scope|
        says_plan(input, q) && is_below(how, w, at, how, w, below) && #[trigger] steps(
            (p, w, at),
            (q, w, below),
            by,
            Seq::empty(),
            setting(how, w, at),
            step,
        ) by {
        lemma_part_is_below(how, w, at, 0);
        lemma_map_steps(of, k, columns, src, set, input, node, how, by, p, w, at);
    }
    lemma_given_step(input, node, how, by, Seq::empty(), may, step);
}

} // verus!
