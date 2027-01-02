//! There is a rule and a run that meet what the theorem of `yaral::lone_answers` asks.
//!
//! `lone_answers::lemma_lone_answers` holds of a text that is read as the rule of
//! `yaral::lone_rule`, for each run that gives it what it asks. A theorem that asks what nothing
//! meets says nothing, so here is such a query ([`lone`]), as the reader makes one but that
//! several parts are at one place, and such a run
//! ([`lemma_some_run`]). The run has one row with the three fields, stored four times, and its
//! environment answers each open value and each box. The pages give a detection for it
//! ([`gives_some`]): the four rows are one group, of which `$n` is 4.
//!
//! What is asked of the schema ([`schema_told`]) is that the three fields are texts and are not
//! repeated. The schema is the catalogue's and no proof reads it: a test does
//! (`catalogue::tests::the_fields_of_the_example_are_texts`).
//!
//! Only code that Verus alone reads: a normal build has none of it.
use super::allowed::{are_met, met_by};
use super::entire::{are_groups_in, are_groups_of, orders};
use super::found_groups::found_by;
use super::lone_rule::counts_once;
use super::meaning::asked::untyped;
use super::meaning::fields::{keyed, root_of, rootless};
use super::meaning::stages::after::{Found, first_of, found_of, group_asked};
use super::meaning::stages::conditions::{
    condition_met, count_of, countable, counts_of, may_lack, rows_met,
};
use super::meaning::stages::copies::{
    along, copies_from, copies_of, groups_read, path_copies, unnested,
};
use super::meaning::stages::data::is_zero;
use super::meaning::stages::events::{
    Member, apart, asked_of, excluded, extends, joined, lines_hold, meeting, options, picks_of,
    times_fit,
};
use super::meaning::stages::groups::{
    Group, GroupKey, during, filters_zero, grouped, has_pivot, hop_edges, keeps, key_of,
    match_value, match_values, meets, passes_zero,
};
use super::meaning::stages::outcomes::{
    argument, assign_all, assignment, calls_of, column as agg_column, counted, is_called_at,
    is_total, totals_fit,
};
use super::meaning::stages::reads::{
    Use, all_uses, crossed, parts_of, reached_by, reading_parts, table_var,
};
use super::meaning::{
    atom, eaches, eaches_of, exists_named, holds as test_holds, ordered, tested, value,
    value_in,
};
use super::members::stands;
use super::ordinary::lemma_in_flat;
use super::rule_asked::said;
use super::rule_met::is_over;
use super::shown::{is_variable, part_in};
use super::stood::plain_query;
use opentide_core::ByteSpan;
use opentide_semantics::env::{Ask, Env, Event, Pick, Reply, Run, RunId, Tuple};
use opentide_semantics::formed::{admits, an_answer, blank, may_answer, nowhere, vouched};
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, time_or_missing};
use opentide_semantics::module::{self as means, Predicate};
use opentide_semantics::nodes::{event_row, fits_name, named, source, stored};
use opentide_semantics::text::fits;
use opentide_semantics::value::{Key, Order, key, keys, two_to};
use opentide_semantics::value::{
    Record, Text, Value, below, column, holds, one, place, value_at, with,
};
use opentide_semantics::words::{Clock, Edges};
use opentide_yaral::reading::Says;
use opentide_yaral::reading::{
    Argument, Call, Kind, Line, Matched as Clause, Operator, Part, Path, Query, Sign, Step as Raw,
    Window as Matched, WindowKind,
};
use vstd::prelude::*;

use super::chosen::spread;
use super::compare::single;
use super::event_rows::has_no_element;
use super::example::{compared, field, line, variable};
use super::fields::Source as Of;
use super::fits::answers_boxes;
use super::laid_fits::of_held;
use super::laid_lines::{has_field, lines_valued};
use super::sourced::named_root;
use super::lone_answers::{has_time, host_is_text, is_lone_run};
use super::lone_fed::{event_read, events_read, own_given, run_read, shaped_at, starts_fit};
use super::lone_grouped::{row_told, rows_told};
use super::lone_met::run_gives;
use super::lone_rule::{gives, is_field, is_lone_rule};
use super::meaning::asked::{Asked, From, Root, Seen, Step, Typing};
use super::meaning::fields::{
    asks_seconds, dotted, elements, field_value, has_key, in_copy, item, looked, own_column,
    path_type, prefix, record, repeats, seen as seen_by, start, step_of, stepped, steps_of,
    takes_list, typed_after, zero,
};
use super::meaning::stages::copies::Copy;
use super::meaning::stages::data::{Source, data_of};
use super::meaning::stages::events::{
    Bound, Ctx as Pages, Held, Picks, asked_at, assigned, bind_lines, bind_rounds, bind_ways,
    bindings, known, none_held, present, ready, rows_of, seen as meant_seen, source_of,
};
use super::meaning::stages::groups::{
    Span, all_intervals, hop_origin, hop_step, hops, intervals, nanos, spans, spans_of, step_name,
    window_of,
};
use super::meaning::stages::reads::{
    is_table, match_by, named as reading_names, once, reads_root, sides, uses, variables,
};
use super::meaning::{typing as meant_typing, value as meant_value};
use super::members::{member_of, options_of};
use super::opened::{behind, items, last_open, raw};
use super::ordinary::{is_choice, only};
use super::own::{names_only, of_a_time, repeated_at};
use super::parts::{children, lemma_preorder, preorder, preorders};
use super::plans::ends_there;
use super::relaid::path_plain;
use super::rule_met::{is_both, is_sum, stands_off};
use super::ruled::ends_fit;
use super::spans::{Lie, lemma_spread_has, lies};
use super::spelled::unique::{reader_name, spelled};
use super::spelled::{own_name, walked, written_as};
use super::stood::{
    all_given, bare_ask, defined, defines, given_by, is_line, lemma_defined, line_at, type_by,
};
use super::unnested::{Reading, shaped_in};
use super::windowed::any_row;
use super::windows::block_start;
use super::zero::is_typed;
use super::zeroed::{path_of as path_in, typed_line, values_typed, zeros_typed};
use crate::told::second;

verus! {

/// Whether a path is these two names, of any variable.
pub(super) open spec fn has_names(path: Path, a: Text, b: Text) -> bool {
    path.known && steps_of(path) == seq![Step::Name(a), Step::Name(b)]
}

/// Whether a path is these two names of `$e`.
pub(super) open spec fn is_named(path: Path, a: Text, b: Text) -> bool {
    path.of@ == "e"@ && has_names(path, a, b)
}

/// Whether the schema says of each of the three fields that it is a text, and of no step to it that
/// it is repeated.
pub(super) open spec fn schema_told(host: Path, kind: Path, id: Path) -> bool {
    forall|path: Path|
        #![trigger steps_of(path)]
        path == host || path == kind || path == id ==> {
            &&& typed_after(start(Root::Udm), steps_of(path)) is Text
            &&& !repeats(start(Root::Udm), steps_of(path))
        }
}

/// The field that a part is.
spec fn path_of(part: Part) -> Path {
    match part.is {
        Kind::Field(path) => path,
        _ => arbitrary(),
    }
}

/// A part at `at` and what is right under it at places that are not `off`.
pub(super) proof fn lemma_off(part: Part, off: ByteSpan)
    requires
        part.at != off,
        forall|i: int|
            0 <= i < children(part).len() ==> stands_off(#[trigger] children(part)[i], off),
    ensures
        stands_off(part, off),
{
}

/// So does a part with nothing under it.
pub(super) proof fn lemma_leaf_off(part: Part, off: ByteSpan)
    requires
        part.at != off,
        part.is is Variable || part.is is Int,
    ensures
        stands_off(part, off),
{
    assert(children(part) =~= Seq::empty());
    lemma_off(part, off);
}

/// `$n + by`, all of it at one place.
fn sum(by: i64, at: ByteSpan, off: Ghost<ByteSpan>) -> (r: Part)
    requires
        at != off@,
    ensures
        r.at == at,
        is_sum(r, by as int),
        stands_off(r, off@),
{
    let first = variable("n", at);
    let number = Part { at, is: Kind::Int(by) };
    let ghost (a, b) = (first, number);
    let r = Part { at, is: Kind::Math(Box::new(first), vec![(Operator::Add, number)]) };
    proof {
        lemma_leaf_off(a, off@);
        lemma_leaf_off(b, off@);
        assert(children(r) =~= seq![a, b]);
        lemma_off(r, off@);
    }
    r
}

/// `$e and $n > 3`, all of it at one place.
fn both(at: ByteSpan, off: Ghost<ByteSpan>) -> (r: Part)
    requires
        at != off@,
    ensures
        is_both(r),
        stands_off(r, off@),
{
    let event = variable("e", at);
    let n = variable("n", at);
    let three = Part { at, is: Kind::Int(3) };
    let ghost (a, b) = (n, three);
    let more = compared(n, Sign::Gt, three, at);
    let ghost (c, d) = (event, more);
    let r = Part { at, is: Kind::And(vec![event, more]) };
    proof {
        lemma_leaf_off(a, off@);
        lemma_leaf_off(b, off@);
        assert(children(d) =~= seq![a, b]);
        lemma_off(d, off@);
        lemma_leaf_off(c, off@);
        assert(children(r) =~= seq![c, d]);
        lemma_off(r, off@);
    }
    r
}

/// The names of the example are ones that the reader makes.
pub(super) proof fn lemma_reader_names()
    ensures
        reader_name("principal"@),
        reader_name("hostname"@),
        reader_name("metadata"@),
        reader_name("product_name"@),
        reader_name("product_log_id"@),
{
    reveal_strlit("principal");
    reveal_strlit("hostname");
    reveal_strlit("metadata");
    reveal_strlit("product_name");
    reveal_strlit("product_log_id");
}

/// The lengths and first letters that tell the names of the example apart.
pub(super) proof fn lemma_words()
    ensures
        "e"@.len() == 1,
        "principal"@.len() == 9,
        "principal"@[0] == 'p',
        "metadata"@.len() == 8,
        "metadata"@[0] == 'm',
        "hostname"@.len() == 8,
        "product_name"@.len() == 12,
        "product_log_id"@.len() == 14,
        "udm"@.len() == 3,
        "graph"@.len() == 5,
        "detection"@.len() == 9,
        "detection"@[0] == 'd',
        "id"@.len() == 2,
        "event_timestamp"@.len() == 15,
        "seconds"@.len() == 7,
        "metadata.id"@.len() == 11,
        "metadata.event_timestamp"@.len() == 24,
        "metadata.event_timestamp"@[0] == 'm',
        "metadata.event_timestamp.seconds"@.len() == 32,
{
    reveal_strlit("e");
    reveal_strlit("principal");
    reveal_strlit("metadata");
    reveal_strlit("hostname");
    reveal_strlit("product_name");
    reveal_strlit("product_log_id");
    reveal_strlit("udm");
    reveal_strlit("graph");
    reveal_strlit("detection");
    reveal_strlit("id");
    reveal_strlit("event_timestamp");
    reveal_strlit("seconds");
    reveal_strlit("metadata.id");
    reveal_strlit("metadata.event_timestamp");
    reveal_strlit("metadata.event_timestamp.seconds");
}

/// A field `a.b` is a plain field where the two are names of the example.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_plain_field(path: Path, a: Text, b: Text)
    requires
        path.known,
        path.steps@.len() == 2,
        path.steps@[0] matches Raw::Name(x) && x@ == a,
        path.steps@[1] matches Raw::Name(y) && y@ == b,
        a == "principal"@ || a == "metadata"@,
        b == "hostname"@ || b == "product_name"@ || b == "product_log_id"@,
        path.of@.len() > 0,
    ensures
        has_names(path, a, b),
        path_plain(path),
        named_root(path) is None,
{
    lemma_words();
    lemma_reader_names();
    let steps = steps_of(path);
    assert(steps =~= seq![Step::Name(a), Step::Name(b)]);
    assert(a != "udm"@ && a != "graph"@ && a != "detection"@);
    assert(prefix(steps) is None);
    assert(path.steps@.map_values(|step: Raw| step_of(step)) =~= steps);
    assert forall|k: int| 0 <= k <= path.steps@.len() implies !of_a_time(
        Root::Udm,
        #[trigger] steps.take(k),
    ) by {
        if k == 2 {
            assert(steps.take(k) =~= steps);
        }
    }
    let raw = path.steps@;
    assert(raw.drop_last().drop_last() =~= Seq::empty());
    assert(raw.drop_last().last() == raw[0]);
    let said = walked(Root::Udm, raw).steps;
    reveal_with_fuel(walked, 3);
    assert(said.len() == 2);
    assert(said.drop_last().drop_last() =~= Seq::empty());
    reveal_with_fuel(written_as, 3);
    assert(written_as(said) =~= a + seq!['.'] + b);
    assert((a + seq!['.'] + b).len() == a.len() + 1 + b.len());
    assert(written_as(said)[0] == a[0]);
    assert(own_name(written_as(said)) is None);
}

/// The rule, with parts at places of their own.
fn lone() -> (r: Query)
    ensures
        exists|host: Path, kind: Path, id: Path| #[trigger]
            is_lone_rule(r, host, kind, id) && is_named(host, "principal"@, "hostname"@)
                && is_named(kind, "metadata"@, "product_name"@) && is_named(
                id,
                "metadata"@,
                "product_log_id"@,
            ),
{
    let count_at = ByteSpan { start: 0, end: 1 };
    let at = ByteSpan { start: 1, end: 2 };
    let last = ByteSpan { start: 2, end: 3 };
    let first = field("e", "principal", "hostname", at);
    let second = field("e", "metadata", "product_name", at);
    let third = field("e", "metadata", "product_log_id", at);
    let ghost (host, kind, id) = (path_of(first), path_of(second), path_of(third));
    proof {
        lemma_words();
        lemma_plain_field(host, "principal"@, "hostname"@);
        lemma_plain_field(kind, "metadata"@, "product_name"@);
        lemma_plain_field(id, "metadata"@, "product_log_id"@);
    }
    let text = Part { at, is: Kind::Text(vec!["opentide".to_owned()]) };
    let events =
        vec![
        line(at, compared(first, Sign::Eq, variable("ip", at), at)),
        line(at, compared(second, Sign::Eq, text, at)),
    ];
    let window = Matched { at, seconds: Some(300), kind: WindowKind::Hop };
    let matched = vec![Clause { at, by: vec![variable("ip", at)], window: Some(window) }];
    let arg = Argument { at, name: None, value: Some(third), value_at: Some(at) };
    let call = Call { name: "count".to_owned(), args: vec![arg], nocase: false };
    let count = Part { at: count_at, is: Kind::Call(call) };
    let one = sum(1, at, Ghost(count_at));
    let two = sum(2, last, Ghost(count_at));
    let outcome =
        vec![
        line(at, compared(variable("n", at), Sign::Eq, count, at)),
        line(at, compared(variable("a", at), Sign::Eq, one, at)),
        line(at, compared(variable("b", at), Sign::Eq, two, at)),
    ];
    let all = both(at, Ghost(count_at));
    let condition = vec![line(at, all)];
    let r = Query {
        at,
        events,
        matched,
        outcome,
        condition,
        options: Vec::new(),
        export: Vec::new(),
        dedup: Vec::new(),
        order: Vec::new(),
        limit: Vec::new(),
        limit_unsaid: false,
        select: Vec::new(),
        unselect: Vec::new(),
        setup: Vec::new(),
    };
    proof {
        assert(window_of(r) == Some(window));
        assert(match_by(r).len() == 1);
        assert(gives(r.outcome@[0], "n"@));
        assert(gives(r.outcome@[1], "a"@));
        assert(gives(r.outcome@[2], "b"@));
        assert(ends_there(r));
        assert(is_lone_rule(r, host, kind, id));
    }
    r
}

// ---- The run
/// The name of the column of a field `a.b`.
pub(super) open spec fn column_of(a: Text, b: Text) -> Text {
    a + seq!['.'] + b
}

pub(super) open spec fn host_column() -> Text {
    column_of("principal"@, "hostname"@)
}

pub(super) open spec fn kind_column() -> Text {
    column_of("metadata"@, "product_name"@)
}

pub(super) open spec fn id_column() -> Text {
    column_of("metadata"@, "product_log_id"@)
}

/// Whether each column of a record is a text or a time.
pub(super) open spec fn is_flat(r: Record) -> bool {
    forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).1 is Str || r[i].1 is Time
}

/// Whether a value is the record, or a text, a time or nothing.
spec fn is_low(v: Value, r: Record) -> bool {
    v == Value::Map(r) || v is Str || v is Time || v is Missing
}

/// The text that the rule's second line compares the product's name with. Which of two it is where
/// the two readings of an escape differ is open, and the run's environment takes the first.
spec fn product(query: Query) -> Text {
    match line_at(query, 1).is {
        Kind::Compare(_, _, right, _) => match right.is {
            Kind::Text(texts) => texts@[0]@,
            _ => arbitrary(),
        },
        _ => arbitrary(),
    }
}

/// The three fields of an event, whose product's name is `t`.
pub(super) open spec fn stored_fields(t: Text) -> Record {
    seq![
        (host_column(), Value::Str(seq!['h'])),
        (kind_column(), Value::Str(t)),
        (id_column(), Value::Str(seq!['i'])),
    ]
}

pub(super) open spec fn the_event(t: Text) -> Event {
    Event { id: seq!['1'], source: "events"@, time: 0, arrived: 0, fields: stored_fields(t) }
}

pub(super) open spec fn the_row(t: Text) -> Record {
    event_row(the_event(t))
}

pub(super) open spec fn the_env(m: means::Module) -> Env {
    Env {
        opened: |name: Text|
            if name == step_name(300) {
                Pick { nth: 0, value: Value::Duration(nanos(300)) }
            } else if name == "yaral:hop_origin"@ {
                Pick { nth: 0, value: Value::Time(0) }
            } else {
                Pick { nth: 0, value: Value::Str(Seq::empty()) }
            },
        boxes: |a: Ask| Reply::Gives(an_answer(m, a.call.holds)),
        ..blank()
    }
}

/// The run: the same stored row four times.
pub(super) open spec fn the_run(t: Text) -> Run {
    Run {
        id: RunId::Nth(0),
        now: 0,
        start: None,
        end: None,
        edges: Edges::RightOpen,
        events: seq![the_event(t), the_event(t), the_event(t), the_event(t)],
        started_by: None,
    }
}

pub(super) open spec fn the_world(m: means::Module, t: Text) -> World {
    World { module: m, env: the_env(m), run: the_run(t), left: 0 }
}

pub(super) open spec fn the_pages(
    m: means::Module,
    source: Text,
    query: Query,
    t: Text,
) -> Pages {
    Pages {
        base: Asked {
            env: the_env(m),
            own: m.tokenizers,
            query: source,
            now: 0,
            search: false,
            said: |name: Text, args: Seq<Value>| an_answer(m, None),
            of: Map::empty(),
            held: Map::empty(),
            typed: Map::empty(),
            counts: Map::empty(),
            totals: Map::<ByteSpan, Value>::empty(),
            grouped: false,
            fields: Map::empty(),
            bounds: None,
        },
        data: data_of(the_env(m), the_run(t)),
        query,
    }
}

pub(super) open spec fn the_lie() -> Lie {
    Lie { hop: true, size: nanos(300), step: nanos(300), origin: 0 }
}

// ---- The row
/// A record with one more text or time stays flat.
proof fn lemma_with_flat(r: Record, name: Text, v: Value)
    requires
        is_flat(r),
        v is Str || v is Time,
    ensures
        is_flat(with(r, name, v)),
    decreases r.len(),
{
    if r.len() > 0 {
        let rest = r.drop_last();
        assert(is_flat(rest));
        lemma_with_flat(rest, name, v);
    }
}

/// The three names differ from each other and from the module's own.
#[verifier::spinoff_prover]
proof fn lemma_columns()
    ensures
        host_column().len() == 18,
        kind_column().len() == 21,
        id_column().len() == 23,
        host_column()[0] == 'p',
        kind_column()[0] == 'm',
        id_column()[0] == 'm',
        "$time"@.len() == 5 && "$time"@[0] == '$' && "$time"@[1] == 't',
        "$arrived"@.len() == 8 && "$arrived"@[0] == '$' && "$arrived"@[1] == 'a',
        "$id"@.len() == 3 && "$id"@[0] == '$' && "$id"@[1] == 'i',
        "$source"@.len() == 7 && "$source"@[0] == '$' && "$source"@[1] == 's',
{
    lemma_words();
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
}

/// The fields are stored as they are.
#[verifier::spinoff_prover]
proof fn lemma_stored(t: Text)
    ensures
        stored(stored_fields(t)) == stored_fields(t),
        is_flat(stored_fields(t)),
{
    reveal_with_fuel(Seq::filter, 4);
    assert(stored(stored_fields(t)) =~= stored_fields(t));
}

/// The three fields are each under its own name, and under no other.
#[verifier::spinoff_prover]
proof fn lemma_fields(t: Text)
    ensures
        value_at(stored_fields(t), host_column()) == Value::Str(seq!['h']),
        value_at(stored_fields(t), kind_column()) == Value::Str(t),
        value_at(stored_fields(t), id_column()) == Value::Str(seq!['i']),
        holds(stored_fields(t), host_column()),
        holds(stored_fields(t), kind_column()),
        holds(stored_fields(t), id_column()),
        forall|c: Text| #[trigger]
            holds(stored_fields(t), c) ==> c == host_column() || c == kind_column() || c
                == id_column(),
{
    lemma_columns();
    let r = stored_fields(t);
    reveal_with_fuel(place, 4);
    assert(r.drop_last().drop_last().drop_last() =~= Seq::empty());
    assert(host_column() != kind_column() && host_column() != id_column() && kind_column()
        != id_column());
}

/// What the row of the event has.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row(t: Text)
    ensures
        is_flat(the_row(t)),
        value_at(the_row(t), host_column()) == Value::Str(seq!['h']),
        value_at(the_row(t), kind_column()) == Value::Str(t),
        value_at(the_row(t), id_column()) == Value::Str(seq!['i']),
        holds(the_row(t), host_column()),
        holds(the_row(t), kind_column()),
        holds(the_row(t), id_column()),
        value_at(the_row(t), "$time"@) == Value::Time(0),
        value_at(the_row(t), "$id"@) == Value::Str(seq!['1']),
        forall|c: Text| #[trigger]
            holds(the_row(t), c) ==> c == host_column() || c == kind_column() || c == id_column()
                || c == "$time"@ || c == "$arrived"@ || c == "$id"@ || c == "$source"@,
{
    hide(stored_fields);
    lemma_stored(t);
    lemma_fields(t);
    lemma_columns();
    let v = the_event(t);
    let a = stored_fields(t);
    let b = with(a, "$time"@, Value::Time(0));
    let c = with(b, "$arrived"@, Value::Time(0));
    let d = with(c, "$id"@, Value::Str(v.id));
    let e = with(d, "$source"@, Value::Str(v.source));
    assert(the_row(t) == e);
    lemma_with_flat(a, "$time"@, Value::Time(0));
    lemma_with_flat(b, "$arrived"@, Value::Time(0));
    lemma_with_flat(c, "$id"@, Value::Str(v.id));
    lemma_with_flat(d, "$source"@, Value::Str(v.source));
    assert forall|n: Text|
        holds(e, n) == (n == "$source"@ || n == "$id"@ || n == "$arrived"@ || n == "$time"@
            || #[trigger] holds(a, n)) && value_at(e, n) == if n == "$source"@ {
            Value::Str(v.source)
        } else if n == "$id"@ {
            Value::Str(v.id)
        } else if n == "$arrived"@ {
            Value::Time(0)
        } else if n == "$time"@ {
            Value::Time(0)
        } else {
            value_at(a, n)
        } by {
        lemma_with(a, "$time"@, Value::Time(0), n);
        lemma_with(b, "$arrived"@, Value::Time(0), n);
        lemma_with(c, "$id"@, Value::Str(v.id), n);
        lemma_with(d, "$source"@, Value::Str(v.source), n);
    }
    assert forall|n: Text| #[trigger] holds(the_row(t), n) implies n == host_column() || n
        == kind_column() || n == id_column() || n == "$time"@ || n == "$arrived"@ || n == "$id"@
        || n == "$source"@ by {
        lemma_with(a, "$time"@, Value::Time(0), n);
        lemma_with(b, "$arrived"@, Value::Time(0), n);
        lemma_with(c, "$id"@, Value::Str(v.id), n);
        lemma_with(d, "$source"@, Value::Str(v.source), n);
    }
    assert(holds(a, host_column()) && holds(a, kind_column()) && holds(a, id_column()));
    assert(!holds(a, "$time"@) && !holds(a, "$id"@));
}

/// Under any name, such a record has a text, a time or nothing.
proof fn lemma_below(r: Record, name: Text, most: nat)
    requires
        is_flat(r),
    ensures
        ({
            let v = below(Value::Map(r), name, most);
            v is Str || v is Time || v is Missing
        }),
    decreases most,
{
    reveal(column);
    if !(most <= 1 || most > name.len()) {
        let at = most - 1;
        let i = place(r, name.take(at));
        if name[at] == '.' && 0 <= i < r.len() {
            assert(r[i].1 is Str || r[i].1 is Time);
            assert(column(r[i].1, name.skip(at + 1)) is Missing);
        } else {
            lemma_below(r, name, at as nat);
        }
    }
}

/// A name looked up in such a value gives such a value.
proof fn lemma_low_looked(r: Record, v: Value, name: Text)
    requires
        is_flat(r),
        is_low(v, r),
    ensures
        is_low(looked(v, name), r),
{
    reveal(column);
    if name.len() > 0 && v == Value::Map(r) {
        if holds(r, name) {
            lemma_place_in(r, name);
        } else {
            lemma_below(r, name, name.len());
        }
    }
}

/// The place of a name that a record holds is in it.
proof fn lemma_place_in(r: Record, name: Text)
    requires
        holds(r, name),
    ensures
        0 <= place(r, name) < r.len(),
    decreases r.len(),
{
    if r.len() > 0 && r.last().0 != name {
        lemma_place_in(r.drop_last(), name);
    }
}

/// Names alone read nothing but such values of such a record, in any copy.
proof fn lemma_low_copy(
    copy: Map<Seq<Text>, nat>,
    of: Typing,
    r: Record,
    value: Value,
    before: Text,
    names: Seq<Text>,
    steps: Seq<Step>,
)
    requires
        is_flat(r),
        is_low(value, r),
        names_only(steps),
    ensures
        is_low(in_copy(copy, of, value, before, names, steps), r),
    decreases steps.len(),
{
    if steps.len() == 0 {
        lemma_low_looked(r, value, before);
    } else {
        let (next, repeated) = stepped(of, steps[0]);
        let rest = steps.skip(1);
        assert(steps[0] is Name);
        assert(names_only(rest)) by {
            assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]) is Name by {
                assert(rest[k] == steps[k + 1]);
            }
        }
        assert(!takes_list(rest)) by {
            if rest.len() > 0 {
                assert(rest[0] is Name);
            }
        }
        let name = steps[0]->Name_0;
        let full = dotted(before, name);
        let down = names.push(name);
        if !repeated {
            lemma_low_copy(copy, next, r, value, full, down, rest);
        } else {
            lemma_low_looked(r, value, full);
            let all = looked(value, full);
            let items = elements(all);
            if copy.dom().contains(down) {
                let found = item(items, copy[down] as int);
                assert(is_low(found, r));
            }
            let found = if copy.dom().contains(down) {
                item(items, copy[down] as int)
            } else {
                Value::Missing
            };
            lemma_low_copy(copy, next, r, found, Seq::empty(), down, rest);
        }
    }
}

/// So such a record has at any names the shape that any schema gives it.
#[verifier::spinoff_prover]
proof fn lemma_shaped(r: Record, under: Seq<Step>)
    requires
        is_flat(r),
        names_only(under),
    ensures
        shaped_at(r, under),
{
    let of = super::laid::message_at(Of::Events);
    let v = Value::Map(r);
    assert forall|read: Reading| read.under == under implies #[trigger] shaped_in(of, v, read) by {
        assert forall|c: Copy|
            #![trigger raw(c, of, v, read.under)]
            is_low(raw(c, of, v, read.under), r) by {
            lemma_low_raw(c, of, r, under);
        }
        assert forall|c: Copy|
            if repeated_at(of, read.under, read.under.len() - 1) {
                forall|i: int|
                    0 <= i < items(c, of, v, read.under).len() ==> !((#[trigger] items(
                        c,
                        of,
                        v,
                        read.under,
                    )[i]) is List) && !(items(c, of, v, read.under)[i] is Missing)
            } else {
                one(#[trigger] raw(c, of, v, read.under)) == raw(c, of, v, read.under)
            } by {
            lemma_low_raw(c, of, r, under);
        }
    }
}

/// What a copy has of the last step is such a value.
proof fn lemma_low_raw(c: Copy, of: Typing, r: Record, under: Seq<Step>)
    requires
        is_flat(r),
        names_only(under),
    ensures
        is_low(raw(c, of, Value::Map(r), under), r),
{
    let v = Value::Map(r);
    let p = last_open(of, under, under.len() - 1);
    let from = behind(c, of, v, under, p);
    lemma_last_open(of, under, under.len() - 1);
    if p > 0 {
        let some = under.take(p);
        assert(names_only(some)) by {
            assert forall|k: int| 0 <= k < some.len() implies (#[trigger] some[k]) is Name by {
                if p <= under.len() {
                    assert(some[k] == under[k]);
                }
            }
        }
        lemma_low_copy(c, of, r, v, Seq::empty(), Seq::empty(), some);
    }
    lemma_low_looked(r, from, spelled(under.subrange(p, under.len() as int)));
}

/// The last open step is one of the first `n`.
proof fn lemma_last_open(of: Typing, steps: Seq<Step>, n: int)
    ensures
        last_open(of, steps, n) <= if n <= 0 {
            0
        } else {
            n
        },
        0 <= last_open(of, steps, n),
    decreases n,
{
    if n > 0 && !repeated_at(of, steps, n - 1) {
        lemma_last_open(of, steps, n - 1);
    }
}

/// The event is one that the theorem takes.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_event_read(t: Text)
    ensures
        event_read(the_row(t)),
{
    hide(the_row);
    hide(shaped_at);
    lemma_row(t);
    lemma_columns();
    let e = the_row(t);
    reveal_strlit("$ph");
    reveal_strlit("$element.");
    assert forall|name: Text| #[trigger] holds(e, name) implies !of_held(name) by {
        if "$ph"@.is_prefix_of(name) {
            assert(name.subrange(0, 3) == "$ph"@);
            assert(name.subrange(0, 3)[0] == name[0] && name.subrange(0, 3)[1] == name[1]);
        }
    }
    assert forall|name: Text| #[trigger]
        holds(e, name) && name.len() > 9 && name.take(9) == "$element."@ implies false by {
        assert(name.take(9)[0] == name[0]);
    }
    assert(has_no_element(e));
    lemma_low_looked(e, Value::Map(e), "$id"@);
    lemma_low_looked(e, Value::Map(e), "$time"@);
    assert forall|path: Path, k: int|
        path_plain(path) && 0 < k <= steps_of(path).len() implies #[trigger] shaped_at(
        e,
        steps_of(path).take(k),
    ) by {
        let some = steps_of(path).take(k);
        let under = path.steps@.map_values(|step: Raw| step_of(step));
        assert(steps_of(path) =~= under);
        assert(names_only(under));
        assert(names_only(some)) by {
            assert forall|i: int| 0 <= i < some.len() implies (#[trigger] some[i]) is Name by {
                assert(some[i] == under[i]);
            }
        }
        lemma_shaped(e, some);
    }
}

/// The run has that row four times, each at the time 0.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_data(m: means::Module, t: Text)
    ensures
        data_of(the_env(m), the_run(t)).events.len() == 4,
        forall|k: int|
            0 <= k < 4 ==> (#[trigger] data_of(the_env(m), the_run(t)).events[k]).record == the_row(
                t,
            ) && data_of(the_env(m), the_run(t)).events[k].time == Some(0int),
        data_of(the_env(m), the_run(t)).stages == Map::<Text, Seq<Source>>::empty(),
{
    hide(stored_fields);
    lemma_row(t);
    let run = the_run(t);
    let v = the_event(t);
    let names = seq!["events"@];
    reveal_strlit("events");
    assert(names[0] == v.source);
    assert(named(names, v.source)) by {
        assert("events"@[0] != '-' && "events"@[0] != '*');
        assert("events"@ =~= seq!['e', 'v', 'e', 'n', 't', 's']);
        assert(fits_name(names[0], v.source)) by {
            reveal_with_fuel(fits_name, 8);
        }
    }
    let table = source(
        run.events,
        names,
        Clock::Time,
        time_or_missing(run.start),
        time_or_missing(run.end),
        run.edges,
    );
    assert(one(time_or_missing(run.start)) is Missing && one(time_or_missing(run.end)) is Missing);
    let tuple = Tuple { row: the_row(t), behind: Set::empty().insert(v.id) };
    assert(run.events.drop_last() =~= seq![v, v, v]);
    assert(seq![v, v, v].drop_last() =~= seq![v, v]);
    assert(seq![v, v].drop_last() =~= seq![v]);
    assert(seq![v].drop_last() =~= Seq::<Event>::empty());
    reveal_with_fuel(Seq::filter, 5);
    assert(table =~= seq![tuple, tuple, tuple, tuple]);
}

// ---- What is read of the event
/// Whether a variable is the event of the run.
pub(super) open spec fn is_there(of: Seen, t: Text) -> bool {
    of.from is Events && of.event == the_row(t) && of.there
}

/// A field of the schema that is a text reads the column of the event.
#[verifier::spinoff_prover]
proof fn lemma_value(q: Asked, path: Path, a: Text, b: Text, text: Text, t: Text)
    requires
        has_names(path, a, b),
        a == "principal"@ || a == "metadata"@,
        b == "hostname"@ || b == "product_name"@ || b == "product_log_id"@,
        typed_after(start(Root::Udm), steps_of(path)) is Text,
        !repeats(start(Root::Udm), steps_of(path)),
        is_there(seen_by(q, path.of@), t),
        value_at(the_row(t), column_of(a, b)) == Value::Str(text),
        holds(the_row(t), column_of(a, b)),
    ensures
        field_value(q, path) == Value::Str(text),
        own_column(From::Events, steps_of(path)) is None,
        path_type(q, path) is Text,
{
    hide(the_row);
    reveal(column);
    lemma_words();
    let of = seen_by(q, path.of@);
    let steps = steps_of(path);
    let name = Step::Name(a);
    let last = Step::Name(b);
    assert(steps =~= seq![name, last]);
    assert(prefix(steps) is None);
    assert(own_column(of.from, steps) is None);
    assert(!asks_seconds(Root::Udm, steps));
    assert(!has_key(steps));
    let top = start(Root::Udm);
    let next = stepped(top, steps[0]).0;
    assert(steps.skip(1) =~= seq![last]);
    assert(steps.skip(1).skip(1) =~= Seq::empty());
    assert(!stepped(top, steps[0]).1 && !stepped(next, steps.skip(1)[0]).1) by {
        reveal_with_fuel(repeats, 3);
    }
    assert(in_copy(of.copy, top, record(of), Seq::empty(), Seq::empty(), steps) == Value::Str(text))
        by {
        reveal_with_fuel(in_copy, 3);
        assert(dotted(dotted(Seq::empty(), a), b) =~= column_of(a, b));
    }
}

/// A choice that has a variable of events has the event of the run for it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_choice(ctx: Pages, p: Picks, v: Text, t: Text)
    requires
        is_choice(ctx, p),
        p.contains_key(v),
        source_of(ctx, v) is Events,
        forall|k: int|
            0 <= k < ctx.data.events.len() ==> (#[trigger] ctx.data.events[k]).record == the_row(t),
    ensures
        is_there(meant_seen(ctx, v, p), t),
{
    hide(the_row);
    let b = p[v];
    assert(p.dom().contains(v));
    assert(options_of(ctx, any_row())(v).contains(b));
    super::by_pivot::lemma_option_row(ctx, v, any_row(), b);
    assert(ctx.data.events[b.row as int].record == the_row(t));
}

/// What such a choice is asked with has that event.
proof fn lemma_asked(ctx: Pages, p: Picks, groups: Copy, held: Held, v: Text, t: Text)
    requires
        is_there(meant_seen(ctx, v, p), t),
        variables(ctx.query).contains(v),
        groups == Map::<Seq<Text>, nat>::empty(),
    ensures
        is_there(seen_by(asked_at(ctx, p, groups, held), v), t),
{
    let vars = variables(ctx.query);
    super::counts::lemma_event_of(ctx, vars, p, v);
}

// ---- The windows
/// The window from 0, which has the events.
pub(super) open spec fn first_window() -> Span {
    Span { start: 0, end: nanos(300), with_start: true, with_end: false }
}

/// The window up to 0, which has not its end and so none of them.
pub(super) open spec fn before_window() -> Span {
    Span { start: -nanos(300), end: 0, with_start: true, with_end: false }
}

// ---- The conjuncts
/// What the rule's lines of `events` and the values of its placeholder read.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_field_read(
    ctx: Pages,
    p: Picks,
    held: Held,
    path: Path,
    a: Text,
    b: Text,
    text: Text,
    t: Text,
)
    requires
        has_names(path, a, b),
        a == "principal"@ || a == "metadata"@,
        b == "hostname"@ || b == "product_name"@ || b == "product_log_id"@,
        typed_after(start(Root::Udm), steps_of(path)) is Text,
        !repeats(start(Root::Udm), steps_of(path)),
        is_there(meant_seen(ctx, path.of@, p), t),
        variables(ctx.query).contains(path.of@),
        value_at(the_row(t), column_of(a, b)) == Value::Str(text),
        holds(the_row(t), column_of(a, b)),
    ensures
        ({
            let q = asked_at(ctx, p, Map::empty(), held);
            &&& field_value(q, path) == Value::Str(text)
            &&& path_type(q, path) is Text
            &&& own_column(From::Events, steps_of(path)) is None
            &&& is_there(seen_by(q, path.of@), t)
        }),
{
    hide(the_row);
    hide(asked_at);
    lemma_asked(ctx, p, Map::empty(), held, path.of@, t);
    lemma_value(asked_at(ctx, p, Map::empty(), held), path, a, b, text, t);
}

/// Whether the pages have four events, each at the time 0.
pub(super) open spec fn all_at_zero(ctx: Pages) -> bool {
    &&& ctx.data.events.len() == 4
    &&& forall|k: int|
        0 <= k < ctx.data.events.len() ==> (#[trigger] ctx.data.events[k]).time == Some(0int)
}

/// What the pages are known to be.
spec fn is_example(ctx: Pages, host: Path, kind: Path, id: Path) -> bool {
    &&& is_lone_rule(ctx.query, host, kind, id)
    &&& is_named(host, "principal"@, "hostname"@)
    &&& is_named(kind, "metadata"@, "product_name"@)
    &&& is_named(id, "metadata"@, "product_log_id"@)
    &&& schema_told(host, kind, id)
    &&& source_of(ctx, "e"@) is Events
    &&& ctx.data.events.len() == 4
    &&& forall|k: int|
        0 <= k < ctx.data.events.len() ==> (#[trigger] ctx.data.events[k]).record == the_row(
            product(ctx.query),
        )
    &&& all_at_zero(ctx)
    &&& forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == "e"@
    &&& forall|i: int, x: Text| #[trigger] defines(ctx.query, i, x) <==> i == 0 && x == "ip"@
    &&& defined(line_at(ctx.query, 0)) == Some(("ip"@, host))
}

/// The value that the line of `$ip` gives is the address, a text.
#[verifier::spinoff_prover]
proof fn lemma_given(ctx: Pages, p: Picks, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_choice(ctx, p),
        p.contains_key("e"@),
    ensures
        given_by(ctx, p, 0) == Value::Str(seq!['h']),
        type_by(ctx, p, 0) is Text,
{
    hide(the_row);
    hide(is_lone_rule);
    hide(asked_at);
    hide(field_value);
    hide(path_type);
    let t = product(ctx.query);
    lemma_row(t);
    super::lone_rule::lemma_lone_rule(ctx.query, host, kind, id);
    assert(variables(ctx.query).contains("e"@));
    lemma_choice(ctx, p, "e"@, t);
    lemma_field_read(ctx, p, none_held(), host, "principal"@, "hostname"@, seq!['h'], t);
}

/// The events of the run are read as the theorem asks.
#[verifier::spinoff_prover]
proof fn lemma_events_read(ctx: Pages, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
    ensures
        events_read(ctx, "e"@),
{
    hide(is_example);
    hide(event_read);
    hide(the_row);
    let t = product(ctx.query);
    lemma_event_read(t);
    assert forall|k: int| 0 <= k < ctx.data.events.len() implies (
    #[trigger] ctx.data.events[k]).record == the_row(t) by {
        reveal(is_example);
    }
    assert forall|b: Bound| #[trigger] is_choice(ctx, only("e"@, b)) implies own_given(ctx, "e"@, b)
        && lines_valued(ctx, "e"@, b) by {
        lemma_all_given(ctx, b, host, kind, id);
        lemma_lines_valued(ctx, b, host, kind, id);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_all_given(ctx: Pages, b: Bound, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_choice(ctx, only("e"@, b)),
    ensures
        all_given(ctx, only("e"@, b)),
{
    hide(the_row);
    hide(given_by);
    let p = only("e"@, b);
    lemma_given(ctx, p, host, kind, id);
    assert forall|i: int| #[trigger] is_line(ctx.query, i) implies present(
        p,
        uses(line_at(ctx.query, i), false),
    ) by {
        assert(i == 0 || i == 1);
        let part = line_at(ctx.query, i);
        if i == 0 {
            lemma_defined(part);
            if let Kind::Compare(x, _, y, _) = part.is {
                assert(uses(part, false) == uses(*x, false) + uses(*y, false));
                assert(uses(*x, false) =~= Seq::empty() || uses(*x, false).len() == 1 && uses(
                    *x,
                    false,
                )[0].var == host.of@);
                assert(uses(*y, false) =~= Seq::empty() || uses(*y, false).len() == 1 && uses(
                    *y,
                    false,
                )[0].var == host.of@);
            }
        } else {
            if let Kind::Compare(x, _, y, _) = part.is {
                assert(uses(part, false) == uses(*x, false) + uses(*y, false));
                assert(uses(*y, false) =~= Seq::empty());
                assert(uses(*x, false).len() == 1 && uses(*x, false)[0].var == kind.of@);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lines_valued(ctx: Pages, b: Bound, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_choice(ctx, only("e"@, b)),
    ensures
        lines_valued(ctx, "e"@, b),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    let p = only("e"@, b);
    let t = product(ctx.query);
    lemma_row(t);
    lemma_choice(ctx, p, "e"@, t);
    assert(variables(ctx.query).contains("e"@));
    assert forall|e: int, path: Path|
        #![trigger has_field(line_at(ctx.query, e), path)]
        is_line(ctx.query, e) && has_field(line_at(ctx.query, e), path) && path.of@
            == "e"@ implies {
        let q = bare_ask(ctx, p);
        &&& single(field_value(q, path))
        &&& own_column(From::Events, steps_of(path)) matches Some(name) ==> !(looked(
            record(seen_by(q, "e"@)),
            name,
        ) is Missing)
    } by {
        lemma_line_field(ctx.query, e, path, host, kind, id);
        if path == host {
            lemma_field_read(ctx, p, none_held(), host, "principal"@, "hostname"@, seq!['h'], t);
        } else {
            lemma_field_read(ctx, p, none_held(), kind, "metadata"@, "product_name"@, t, t);
        }
    }
}

/// A field that a comparison of two parts with nothing under them reads is one of the two.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sides_field(part: Part, path: Path)
    requires
        part.is matches Kind::Compare(x, _, y, _) && children(*x).len() == 0 && children(*y).len()
            == 0,
        has_field(part, path),
    ensures
        part.is matches Kind::Compare(x, _, y, _) && (x.is == Kind::Field(path) || y.is
            == Kind::Field(path)),
{
    let k = choose|k: int|
        0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is == Kind::Field(path);
    if let Kind::Compare(x, _, y, _) = part.is {
        assert(children(part) =~= seq![*x, *y]);
        assert(children(*x) =~= Seq::empty());
        assert(children(*y) =~= Seq::empty());
        lemma_preorder(part);
        lemma_preorder(*x);
        lemma_preorder(*y);
        assert(preorders(Seq::<Part>::empty()) =~= Seq::empty());
        assert(preorder(*x) =~= seq![*x]);
        assert(preorder(*y) =~= seq![*y]);
        assert(seq![*x, *y].drop_last() =~= seq![*x]);
        assert(seq![*x].drop_last() =~= Seq::empty());
        reveal_with_fuel(preorders, 3);
        assert(preorders(seq![*x, *y]) =~= seq![*x, *y]);
        assert(preorder(part) =~= seq![part, *x, *y]);
    }
}

/// The lines of `events` read the address and the field that is compared.
#[verifier::spinoff_prover]
proof fn lemma_line_field(query: Query, e: int, path: Path, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
        is_line(query, e),
        has_field(line_at(query, e), path),
    ensures
        path == host || path == kind,
{
    assert(e == 0 || e == 1);
    let part = line_at(query, e);
    if let Kind::Compare(x, _, y, _) = part.is {
        assert(children(*x) =~= Seq::empty());
        assert(children(*y) =~= Seq::empty());
        lemma_sides_field(part, path);
    }
}

/// Each row that the lines read has an address and an id.
#[verifier::spinoff_prover]
proof fn lemma_rows_told(ctx: Pages, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
    ensures
        rows_told(ctx, id),
{
    hide(is_example);
    hide(row_told);
    assert forall|b: Bound| #[trigger]
        is_choice(ctx, only("e"@, b)) && all_given(ctx, only("e"@, b)) implies row_told(
        ctx,
        member_of(ctx, only("e"@, b)),
        id,
    ) by {
        lemma_row_told(ctx, b, host, kind, id);
    }
}

/// What the placeholders hold: the address alone, a text that the first line gives.
#[verifier::spinoff_prover]
proof fn lemma_bound(ctx: Pages, p: Picks, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_choice(ctx, p),
        p.contains_key("e"@),
    ensures
        bindings(ctx, p, Map::empty()).values.contains_key("ip"@),
        bindings(ctx, p, Map::empty()).values["ip"@] == Value::Str(seq!['h']),
        !bindings(ctx, p, Map::empty()).typed.dom().contains("n"@),
        bindings(ctx, p, Map::empty()).typed.dom().contains("ip"@),
        bindings(ctx, p, Map::empty()).typed["ip"@] is Text,
        bindings(ctx, p, Map::empty()).by.contains(0),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(path_type);
    let none = Map::<Seq<Text>, nat>::empty();
    let t = product(ctx.query);
    lemma_row(t);
    assert(variables(ctx.query).contains("e"@));
    lemma_choice(ctx, p, "e"@, t);
    lemma_field_read(ctx, p, none_held(), host, "principal"@, "hostname"@, seq!['h'], t);
    let first = line_at(ctx.query, 0);
    let second = line_at(ctx.query, 1);
    lemma_defined(first);
    assert(ctx.query.events@.len() == 2);
    let ways = sides(first);
    let other = ways[0].1;
    assert(sides(second) =~= Seq::empty()) by {
        if let Kind::Compare(x, _, y, _) = second.is {
            assert(x.is is Field && y.is is Text);
        }
    }
    assert(present(p, uses(other, false)));
    assert(known(none_held(), reading_names(other)));
    assert(ready(p, none_held(), other));
    let q = asked_at(ctx, p, none, none_held());
    assert(meant_value(q, other, 0) == field_value(q, host) && meant_typing(q, other) == path_type(
        q,
        host,
    )) by {
        reveal(asked_at);
        super::stood::lemma_field_worth(q, other, host, 0);
    }
    let then = assigned(none_held(), "ip"@, Value::Str(seq!['h']), path_type(q, host), 0);
    assert(bind_ways(ctx, p, none, none_held(), 0, ways) == then);
    assert(ways.skip(1) =~= Seq::empty());
    assert(bind_ways(ctx, p, none, then, 0, ways) == then) by {
        reveal_with_fuel(bind_ways, 2);
    }
    assert(bind_ways(ctx, p, none, then, 1, sides(second)) == then);
    assert(bind_lines(ctx, p, none, none_held(), 2) == then) by {
        reveal_with_fuel(bind_lines, 3);
    }
    assert(bind_lines(ctx, p, none, then, 2) == then) by {
        reveal_with_fuel(bind_lines, 3);
    }
    assert(bind_rounds(ctx, p, none, 2) == then) by {
        reveal_with_fuel(bind_rounds, 3);
    }
    lemma_words();
    reveal_strlit("n");
    reveal_strlit("ip");
    assert("n"@.len() == 1 && "ip"@.len() == 2);
}

#[verifier::spinoff_prover]
proof fn lemma_row_told(ctx: Pages, b: Bound, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_choice(ctx, only("e"@, b)),
    ensures
        row_told(ctx, member_of(ctx, only("e"@, b)), id),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(bindings);
    let p = only("e"@, b);
    let t = product(ctx.query);
    lemma_row(t);
    assert(variables(ctx.query).contains("e"@));
    lemma_choice(ctx, p, "e"@, t);
    lemma_bound(ctx, p, host, kind, id);
    let held = bindings(ctx, p, Map::empty());
    lemma_field_read(ctx, p, held, id, "metadata"@, "product_log_id"@, seq!['i'], t);
}

/// A field of the placeholder has the type that the schema says.
#[verifier::spinoff_prover]
proof fn lemma_typed(ctx: Pages, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
    ensures
        values_typed(ctx),
        zeros_typed(ctx),
{
    hide(is_example);
    hide(given_by);
    hide(type_by);
    assert forall|y: Text, a: int, p: Picks|
        #![trigger defines(ctx.query, a, y), is_choice(ctx, p)]
        defines(ctx.query, a, y) && is_choice(ctx, p) && p.contains_key(
            path_in(ctx.query, a).of@,
        ) implies !(given_by(ctx, p, a) is List) && ((exists|b: int|
        b != a && #[trigger] defines(ctx.query, b, y)) ==> is_typed(
        given_by(ctx, p, a),
        type_by(ctx, p, a),
    )) by {
        lemma_line_typed(ctx, p, a, y, host, kind, id);
        assert forall|b: int| b != a implies !#[trigger] defines(ctx.query, b, y) by {
            reveal(is_example);
        }
    }
    assert forall|y: Text, a: int, p: Picks|
        #![trigger typed_line(ctx, p, a, y)]
        typed_line(ctx, p, a, y) && is_choice(ctx, p) implies is_typed(
        given_by(ctx, p, a),
        type_by(ctx, p, a),
    ) by {
        lemma_line_typed(ctx, p, a, y, host, kind, id);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_line_typed(ctx: Pages, p: Picks, a: int, y: Text, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        defines(ctx.query, a, y),
        is_choice(ctx, p),
        p.contains_key(path_in(ctx.query, a).of@),
    ensures
        given_by(ctx, p, a) is Str,
        type_by(ctx, p, a) is Text,
{
    hide(given_by);
    hide(type_by);
    hide(the_row);
    assert(a == 0);
    assert(path_in(ctx.query, a) == host);
    lemma_given(ctx, p, host, kind, id);
}

/// The windows of the run start and end at times that fit.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_windows(ctx: Pages, m: means::Module, asked: Matched)
    requires
        window_of(ctx.query) == Some(asked),
        asked.kind is Hop,
        asked.seconds == Some(300i64),
        ctx.base.env == the_env(m),
        forall|v: Text| #[trigger]
            variables(ctx.query).contains(v) ==> source_of(ctx, v) is Events,
        all_at_zero(ctx),
    ensures
        lies(ctx.base.env, asked, the_lie()),
        starts_fit(ctx, the_lie()),
        ends_fit(ctx),
{
    lemma_lies(m, asked);
    let size = nanos(300);
    assert(starts_fit(ctx, the_lie())) by {
        assert(block_start(0, size, 0) == 0);
    }
    assert forall|span: Option<Span>| #[trigger] spans(ctx).contains(span) implies (
    span matches Some(sp) ==> fits(sp.end)) by {
        let all = spans_of(ctx, asked);
        let k = choose|k: int| 0 <= k < spans(ctx).len() && spans(ctx)[k] == span;
        assert(span == Some(all[k]));
        assert(all.contains(all[k]));
        lemma_span_two(ctx, m, asked, all[k]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lies(m: means::Module, asked: Matched)
    requires
        asked.kind is Hop,
        asked.seconds == Some(300i64),
    ensures
        lies(the_env(m), asked, the_lie()),
        hop_edges(the_env(m)) == (true, false),
        hop_step(the_env(m), 300) == nanos(300),
        hop_origin(the_env(m)) == 0,
{
    reveal_strlit("yaral:hop_step:");
    reveal_strlit("yaral:hop_origin");
    reveal_strlit("yaral:hop_edges");
    let step = step_name(300);
    assert(step[10] == 's') by {
        assert(step[10] == "yaral:hop_step:"@[10]);
    }
    assert("yaral:hop_origin"@ != step);
    assert("yaral:hop_edges"@ != step) by {
        assert("yaral:hop_edges"@[10] == 'e');
    }
    assert("yaral:hop_edges"@ != "yaral:hop_origin"@) by {
        assert("yaral:hop_edges"@.len() == 15 && "yaral:hop_origin"@.len() == 16);
    }
}

/// When the rows of the run are: at 0.
#[verifier::spinoff_prover]
proof fn lemma_when(ctx: Pages, at: (int, int))
    requires
        forall|v: Text| #[trigger]
            variables(ctx.query).contains(v) ==> source_of(ctx, v) is Events,
        all_at_zero(ctx),
        all_intervals(ctx).contains(at),
    ensures
        at == (0int, 0int),
{
    let vars = variables(ctx.query);
    let f = |v: Text| intervals(ctx, v, rows_of(ctx, v));
    assert(all_intervals(ctx) == spread(vars, f));
    lemma_spread_has(vars, f, at);
    let i = choose|i: int| 0 <= i < vars.len() && f(#[trigger] vars[i]).contains(at);
    assert(vars.contains(vars[i]));
    let rows = ctx.data.events;
    assert(source_of(ctx, vars[i]) is Events);
    assert(f(vars[i]) == intervals(ctx, vars[i], rows));
    lemma_all_zero(ctx, vars[i], rows);
    let k = choose|k: int| 0 <= k < f(vars[i]).len() && #[trigger] f(vars[i])[k] == at;
}

/// Rows of events at the time 0 are at no other.
proof fn lemma_all_zero(ctx: Pages, v: Text, rows: Seq<Source>)
    requires
        source_of(ctx, v) is Events,
        forall|k: int| 0 <= k < rows.len() ==> (#[trigger] rows[k]).time == Some(0int),
    ensures
        forall|k: int|
            0 <= k < intervals(ctx, v, rows).len() ==> #[trigger] intervals(ctx, v, rows)[k] == (
            0int,
            0int,
        ),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let less = rows.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]).time == Some(
            0int,
        ) by {
            assert(less[k] == rows[k]);
        }
        lemma_all_zero(ctx, v, less);
        let last = rows.last();
        assert(last == rows[rows.len() - 1]);
        assert(during(ctx, v, last) == Some((0int, 0int)));
        let before = intervals(ctx, v, less);
        assert(intervals(ctx, v, rows) == before.push((0int, 0int)));
    }
}

/// A window of the run is the one that starts at 0, or the one that ends there.
#[verifier::spinoff_prover]
proof fn lemma_span_two(ctx: Pages, m: means::Module, asked: Matched, s: Span)
    requires
        asked.kind is Hop,
        asked.seconds == Some(300i64),
        ctx.base.env == the_env(m),
        forall|v: Text| #[trigger]
            variables(ctx.query).contains(v) ==> source_of(ctx, v) is Events,
        all_at_zero(ctx),
        spans_of(ctx, asked).contains(s),
    ensures
        s == first_window() || s == before_window(),
{
    let env = the_env(m);
    let size = nanos(300);
    lemma_lies(m, asked);
    let all = all_intervals(ctx);
    let f = |at: (int, int)| hops(env, at.0, at.1, size, hop_step(env, 300), hop_origin(env));
    assert(spans_of(ctx, asked) == once(spread(all, f)));
    super::spans::lemma_once_has(spread(all, f), s);
    lemma_spread_has(all, f, s);
    let i = choose|i: int| 0 <= i < all.len() && f(#[trigger] all[i]).contains(s);
    assert(all.contains(all[i]));
    lemma_when(ctx, all[i]);
    let some = hops(env, 0, 0, size, size, 0);
    assert(f(all[i]) == some);
    let k = choose|k: int| 0 <= k < some.len() && some[k] == s;
    assert((0 - size - 0) / size == -1) by {
        assert(size == 300_000_000_000int);
    }
    assert((0int - 0) / size == 0) by {
        assert(size == 300_000_000_000int);
    }
    assert(s.end == (-1 + k) * size + size);
    assert(k == 0 || k == 1);
    assert(size == 300_000_000_000int);
}

/// The environment is admitted, and answers each box and each open value.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_run_read(m: means::Module, source: Text, query: Query, t: Text)
    requires
        data_of(the_env(m), the_run(t)).stages == Map::<Text, Seq<Source>>::empty(),
    ensures
        run_read(the_pages(m, source, query, t), the_world(m, t)),
        !second(the_env(m), "yaral:same_event"@),
{
    lemma_admitted(m);
    let q = the_pages(m, source, query, t).base;
    let w = the_world(m, t);
    assert(answers_boxes(q, w));
    assert forall|name: Text|
        one(#[trigger] zero(q, Typing::Unknown(name))) == zero(q, Typing::Unknown(name)) by {}
}

#[verifier::spinoff_prover]
proof fn lemma_admitted(m: means::Module)
    ensures
        admits(m, the_env(m)),
{
    assert forall|holds: Option<Box<Predicate>>|
        may_answer(m, holds, #[trigger] an_answer(m, holds)) by {
        match holds {
            None => {
                assert(may_answer(m, holds, Value::Missing));
            },
            Some(p) => {
                if exists|v: Value| #[trigger] vouched(nowhere(m), *p, v) {
                    let v = choose|v: Value| #[trigger] vouched(nowhere(m), *p, v);
                    assert(may_answer(m, holds, v));
                } else {
                    assert(may_answer(m, holds, Value::Missing));
                }
            },
        }
    }
}

/// What is known of the pages of that run.
#[verifier::spinoff_prover]
proof fn lemma_is_example(
    m: means::Module,
    source: Text,
    query: Query,
    host: Path,
    kind: Path,
    id: Path,
)
    requires
        is_lone_rule(query, host, kind, id),
        is_named(host, "principal"@, "hostname"@),
        is_named(kind, "metadata"@, "product_name"@),
        is_named(id, "metadata"@, "product_log_id"@),
        schema_told(host, kind, id),
    ensures
        is_example(the_pages(m, source, query, product(query)), host, kind, id),
{
    hide(is_lone_rule);
    hide(the_row);
    hide(the_env);
    let ctx = the_pages(m, source, query, product(query));
    lemma_data(m, product(query));
    super::lone_rule::lemma_lone_rule(query, host, kind, id);
    super::lone_rule::lemma_rule_of_events(query, host, kind, id);
    assert(ctx.data.stages.dom() =~= Set::<Text>::empty());
    assert(source_of(ctx, "e"@) is Events);
}

/// The run gives the rule all that is asked of a run.
#[verifier::spinoff_prover]
proof fn lemma_gives(
    m: means::Module,
    source: Text,
    query: Query,
    asked: Matched,
    host: Path,
    kind: Path,
    id: Path,
)
    requires
        window_of(query) == Some(asked),
        is_example(the_pages(m, source, query, product(query)), host, kind, id),
        events_read(the_pages(m, source, query, product(query)), "e"@),
        rows_told(the_pages(m, source, query, product(query)), id),
        values_typed(the_pages(m, source, query, product(query))),
    ensures
        run_gives(
            the_pages(m, source, query, product(query)),
            asked,
            the_world(m, product(query)),
            the_lie(),
            id,
        ),
        has_time(the_pages(m, source, query, product(query))),
        !second(the_env(m), "yaral:same_event"@),
{
    hide(is_lone_rule);
    hide(the_row);
    hide(the_env);
    hide(events_read);
    hide(rows_told);
    hide(values_typed);
    hide(run_read);
    hide(ends_fit);
    hide(starts_fit);
    hide(lies);
    let ctx = the_pages(m, source, query, product(query));
    super::lone_rule::lemma_lone_rule(query, host, kind, id);
    lemma_data(m, product(query));
    assert forall|v: Text| #[trigger] variables(ctx.query).contains(v) implies source_of(ctx, v)
        is Events by {
        reveal(is_example);
    }
    lemma_windows(ctx, m, asked);
    lemma_run_read(m, source, query, product(query));
    assert(has_time(ctx)) by {
        assert(ctx.data.events[0].time is Some);
    }
    assert(nanos(300) <= i64::MAX);
}

// ---- The detection
/// Whether the pages give a detection: there are groups of the query, with a value that the pages
/// allow for each aggregate, and whichever these are, one of the groups meets the condition.
pub(super) open spec fn gives_some(ctx: Pages) -> bool {
    &&& exists|groups: Seq<Group>, totals: Seq<Map<ByteSpan, Value>>| #[trigger]
        are_met(ctx, groups, totals)
    &&& forall|groups: Seq<Group>, totals: Seq<Map<ByteSpan, Value>>| #[trigger]
        are_met(ctx, groups, totals) ==> met_by(ctx, groups, totals).len() > 0
}

/// What the pages are besides their events: a rule's, with no stage, by an environment that takes
/// the first reading of everything that is open.
pub(super) open spec fn is_first(ctx: Pages) -> bool {
    &&& !ctx.base.search
    &&& ctx.data.stages == Map::<Text, Seq<Source>>::empty()
    &&& forall|name: Text| !#[trigger] second(ctx.base.env, name)
}

/// The key of the group of the window from 0: the address.
pub(super) open spec fn the_key(span: Span) -> GroupKey {
    GroupKey {
        span: Some(span),
        values: as_keys(seq![Value::Str(seq!['h'])]),
        rows: Map::empty(),
        held: Map::empty(),
    }
}

/// The group of some members with the address.
pub(super) open spec fn the_group(span: Span, members: Seq<Member>) -> Group {
    Group { key: the_key(span), values: seq![Value::Str(seq!['h'])], members }
}

/// A walk along some steps of an event makes a copy at least.
proof fn lemma_along_some(
    copy: Copy,
    of: Typing,
    value: Value,
    before: Text,
    names: Seq<Text>,
    steps: Seq<Step>,
)
    ensures
        along(copy, of, value, before, names, steps).len() > 0,
    decreases steps.len(),
{
    if steps.len() > 0 {
        let (next, repeated) = stepped(of, steps[0]);
        let rest = steps.skip(1);
        match steps[0] {
            Step::Name(name) => {
                let full = dotted(before, name);
                let down = names.push(name);
                if !repeated {
                    lemma_along_some(copy, next, value, full, down, rest);
                    assert(along(copy, of, value, before, names, steps) == along(
                        copy,
                        next,
                        value,
                        full,
                        down,
                        rest,
                    ));
                } else {
                    let items = elements(looked(value, full));
                    lemma_along_some(copy, next, Value::List(items), Seq::empty(), down, rest);
                    lemma_along_some(copy, next, Value::Missing, Seq::empty(), down, rest);
                    if copy.dom().contains(down) {
                        lemma_along_some(
                            copy,
                            next,
                            item(items, copy[down] as int),
                            Seq::empty(),
                            down,
                            rest,
                        );
                    }
                    if items.len() > 0 {
                        let each = Seq::new(
                            items.len(),
                            |i: int|
                                along(
                                    copy.insert(down, i as nat),
                                    next,
                                    items[i],
                                    Seq::empty(),
                                    down,
                                    rest,
                                ),
                        );
                        lemma_along_some(
                            copy.insert(down, 0nat),
                            next,
                            items[0],
                            Seq::empty(),
                            down,
                            rest,
                        );
                        lemma_in_flat(each, each[0][0]);
                        assert(each[0].contains(each[0][0]));
                    }
                }
            },
            Step::Key(key) => {
                let held = keyed(looked(value, before), key);
                lemma_along_some(copy, next, held, Seq::empty(), names, rest);
            },
            Step::Place(at) => {
                let picked = item(elements(looked(value, before)), at);
                lemma_along_some(copy, next, picked, Seq::empty(), names, rest);
            },
        }
    }
}

/// An event has a copy at least, for any reads.
proof fn lemma_copies_some(from: From, event: Record, read: Seq<Path>)
    ensures
        copies_from(from, event, read, Map::empty()).len() > 0,
    decreases read.len(),
{
    if read.len() > 0 {
        lemma_copies_some(from, event, read.drop_last());
        let before = copies_from(from, event, read.drop_last(), Map::empty());
        let path = read.last();
        let each = before.map_values(|c: Copy| path_copies(from, event, path, c));
        let steps = steps_of(path);
        lemma_along_some(
            before[0],
            start(root_of(from, steps)),
            Value::Map(event),
            Seq::empty(),
            Seq::empty(),
            rootless(steps),
        );
        assert(each[0] == path_copies(from, event, path, before[0]));
        assert(each[0].contains(each[0][0]));
        lemma_in_flat(each, each[0][0]);
    }
}

/// The variable of the rule is listed alone.
proof fn lemma_one_variable(ctx: Pages)
    requires
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == "e"@,
    ensures
        variables(ctx.query) =~= seq!["e"@],
{
    let vars = variables(ctx.query);
    assert(vars.contains("e"@));
    super::members::lemma_variables_once(ctx);
    if vars.len() > 1 {
        assert(vars.contains(vars[0]));
        assert(vars.contains(vars[1]));
    }
}

/// Each joined row of a window has the event and the address, and the window meets 0.
#[verifier::spinoff_prover]
proof fn lemma_joined_are(ctx: Pages, span: Span, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_first(ctx),
    ensures
        forall|m: Member| #[trigger]
            joined(ctx, keeps(ctx, Some(span))).contains(m) ==> {
                &&& m.picks.contains_key("e"@)
                &&& m.held.values.contains_key("ip"@)
                &&& m.held.values["ip"@] == Value::Str(seq!['h'])
                &&& !m.held.typed.dom().contains("n"@)
                &&& meets(span, 0, 0)
            },
{
    hide(is_lone_rule);
    hide(the_row);
    hide(plain_query);
    hide(joined);
    hide(bindings);
    hide(lines_hold);
    let query = ctx.query;
    let keep = keeps(ctx, Some(span));
    let vars = seq!["e"@];
    super::lone_rule::lemma_lone_rule(query, host, kind, id);
    lemma_one_variable(ctx);
    assert(plain_query(ctx)) by {
        assert(variables(query).contains("e"@));
        super::lone_answers::lemma_lone_plain(ctx);
    }
    assert forall|m: Member| #[trigger] joined(ctx, keep).contains(m) implies {
        &&& m.picks.contains_key("e"@)
        &&& m.held.values.contains_key("ip"@)
        &&& m.held.values["ip"@] == Value::Str(seq!['h'])
        &&& !m.held.typed.dom().contains("n"@)
        &&& meets(span, 0, 0)
    } by {
        super::aboved::lemma_row_picks(ctx, vars, Some(span), m);
        assert(vars[0] == "e"@);
        lemma_bound(ctx, m.picks, host, kind, id);
        let every = super::chosen::all_picks(vars, options_of(ctx, keep));
        let k = choose|k: int| 0 <= k < every.len() && every[k] == m.picks;
        super::chosen::lemma_picks_named(vars, options_of(ctx, keep), k);
        assert(vars.contains("e"@));
        let b = m.picks["e"@];
        super::by_pivot::lemma_option_row(ctx, "e"@, keep, b);
        assert(ctx.data.events[b.row as int].time == Some(0int));
    }
}

/// The line of the product's name holds of the event, and the values are all right for the join.
#[verifier::spinoff_prover]
proof fn lemma_stands(ctx: Pages, b: Bound, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_first(ctx),
        is_choice(ctx, only("e"@, b)),
    ensures
        stands(ctx, member_of(ctx, only("e"@, b))),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(bindings);
    let query = ctx.query;
    let p = only("e"@, b);
    let t = product(query);
    super::lone_rule::lemma_lone_rule(query, host, kind, id);
    lemma_row(t);
    lemma_choice(ctx, p, "e"@, t);
    lemma_bound(ctx, p, host, kind, id);
    let member = member_of(ctx, p);
    assert(p.contains_key("e"@));
    assert(member.picks != Map::<Text, Bound>::empty());
    assert(apart(ctx, p)) by {
        assert(!second(ctx.base.env, "yaral:same_event"@));
    }
    assert(lines_hold(ctx, member)) by {
        lemma_kind_holds(ctx, b, host, kind, id);
        assert forall|i: int| 0 <= i < query.events@.len() implies match (
        #[trigger] query.events@[i]).says {
            Says::Part(part) => member.held.by.contains(i) || !(present(p, uses(part, false))
                && known(member.held, reading_names(part))) || test_holds(
                asked_of(ctx, member),
                part,
                0,
            ),
            _ => true,
        } by {
            assert(i == 0 || i == 1);
        }
    }
    assert(times_fit(ctx, p)) by {
        let vars = variables(query);
        assert forall|g: int| 0 <= g < vars.len() implies source_of(
            ctx,
            #[trigger] vars[g],
        ) is Events by {
            assert(vars.contains(vars[g]));
        }
    }
    assert(passes_zero(ctx, member.held)) by {
        reveal_strlit("ip");
        let by = match_by(query);
        assert forall|i: int| 0 <= i < by.len() implies match (#[trigger] by[i]).is {
            Kind::Variable(x) => filters_zero(ctx, x@) && member.held.values.contains_key(x@)
                ==> !is_zero(
                member.held.values[x@],
                if member.held.typed.contains_key(x@) {
                    member.held.typed[x@]
                } else {
                    untyped()
                },
            ),
            _ => true,
        } by {
            assert(i == 0);
        }
    }
}

/// `$e.metadata.product_name = "..."` holds of the event.
#[verifier::spinoff_prover]
proof fn lemma_kind_holds(ctx: Pages, b: Bound, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_first(ctx),
        is_choice(ctx, only("e"@, b)),
    ensures
        test_holds(asked_of(ctx, member_of(ctx, only("e"@, b))), line_at(ctx.query, 1), 0),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(bindings);
    let query = ctx.query;
    let p = only("e"@, b);
    let t = product(query);
    lemma_row(t);
    lemma_choice(ctx, p, "e"@, t);
    let held = bindings(ctx, p, Map::empty());
    lemma_field_read(ctx, p, held, kind, "metadata"@, "product_name"@, t, t);
    let q = asked_of(ctx, member_of(ctx, p));
    assert(q == asked_at(ctx, p, Map::empty(), held));
    assert(q.totals == Map::<ByteSpan, Value>::empty() && !q.grouped && q.env == ctx.base.env) by {
        reveal(asked_at);
    }
    assert(!second(ctx.base.env, "yaral:string_escape"@));
    let part = line_at(query, 1);
    if let Kind::Compare(left, _, right, _) = part.is {
        assert(eaches(*left) =~= Seq::empty() && eaches(*right) =~= Seq::empty());
        assert(value_in(q, *left, 1, None) == Value::Str(t)) by {
            lemma_words();
        }
        assert(value_in(q, *right, 1, None) == Value::Str(t));
        assert(eaches_of(part) =~= Seq::empty());
        assert(atom(q, part, 0, None));
        assert(tested(q, part, 0));
    }
}

/// The window from 0 leaves a variable of events a row of each of the four events.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_option_there(ctx: Pages, v: Text, n: int) -> (b: Bound)
    requires
        source_of(ctx, v) is Events,
        all_at_zero(ctx),
        ctx.query.setup@.len() == 0,
        0 <= n < 4,
    ensures
        options(ctx, v, keeps(ctx, Some(first_window()))).contains(b),
        b.row == n,
{
    let query = ctx.query;
    let span = first_window();
    let keep = keeps(ctx, Some(span));
    let rows = rows_of(ctx, v);
    assert(rows == ctx.data.events);
    assert(rows[n].time == Some(0int));
    assert(meets(span, 0, 0));
    assert(keep(v, rows[n]));
    let read = unnested(query, v);
    let copies = copies_of(From::Events, rows[n].record, read);
    lemma_copies_some(From::Events, rows[n].record, read);
    let c = copies[0];
    let bound = Bound { row: n as nat, copy: c };
    let fits_setup = |c: Copy| !excluded(ctx, v, rows[n].record, c);
    assert(fits_setup(c));
    assert(copies.contains(c));
    copies.lemma_filter_contains(fits_setup, 0);
    let left = copies.filter(fits_setup);
    let k = choose|k: int| 0 <= k < left.len() && left[k] == c;
    let each = Seq::new(
        rows.len(),
        |i: int|
            if keep(v, rows[i]) {
                copies_of(source_of(ctx, v), rows[i].record, unnested(query, v)).filter(
                    |c: Copy| !excluded(ctx, v, rows[i].record, c),
                ).map_values(|c: Copy| Bound { row: i as nat, copy: c })
            } else {
                Seq::empty()
            },
    );
    assert(options(ctx, v, keep) == each.flatten());
    assert(each[n][k] == bound);
    assert(each[n].contains(bound));
    lemma_in_flat(each, bound);
    bound
}

/// Picks of rows that a window keeps are picks of rows of the query.
pub(super) proof fn lemma_kept_choice(
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    p: Picks,
)
    requires
        forall|v: Text| #[trigger] p.dom().contains(v) ==> options(ctx, v, keep).contains(p[v]),
    ensures
        is_choice(ctx, p),
{
    assert forall|v: Text| #[trigger] p.dom().contains(v) implies options_of(ctx, any_row())(
        v,
    ).contains(p[v]) by {
        super::windowed::lemma_options_kept(ctx, v, keep);
        let every = options(ctx, v, any_row());
        let kept = |b: Bound| keep(v, rows_of(ctx, v)[b.row as int]);
        every.lemma_filter_contains_rev(kept, p[v]);
    }
}

/// Picks that give each variable one of its options are among all picks.
pub(super) proof fn lemma_picks_there(vars: Seq<Text>, of: spec_fn(Text) -> Seq<Bound>, p: Picks)
    requires
        vars.no_duplicates(),
        p.dom() == vars.to_set(),
        forall|v: Text| #[trigger] vars.contains(v) ==> of(v).contains(p[v]),
    ensures
        super::chosen::all_picks(vars, of).contains(p),
    decreases vars.len(),
{
    if vars.len() == 0 {
        assert(p =~= Map::empty()) by {
            assert forall|v: Text| !p.dom().contains(v) by {
                assert(!vars.contains(v));
            }
        }
        assert(super::chosen::all_picks(vars, of)[0] == p);
    } else {
        let (less, var) = (vars.drop_last(), vars.last());
        assert(less.push(var) =~= vars);
        let q = p.remove(var);
        assert(q.dom() =~= less.to_set()) by {
            assert forall|v: Text| q.dom().contains(v) == less.to_set().contains(v) by {
                if less.contains(v) {
                    let i = choose|i: int| 0 <= i < less.len() && less[i] == v;
                    assert(vars[i] == v && vars[vars.len() - 1] == var);
                    assert(vars.contains(v));
                }
                if vars.contains(v) && v != var {
                    let i = choose|i: int| 0 <= i < vars.len() && vars[i] == v;
                    assert(less[i] == v);
                }
            }
        }
        assert forall|v: Text| #[trigger] less.contains(v) implies of(v).contains(q[v]) by {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == v;
            assert(vars[i] == v && vars[vars.len() - 1] == var);
            assert(vars.contains(v));
        }
        lemma_picks_there(less, of, q);
        super::chosen::lemma_picks_push(less, var, of);
        let before = super::chosen::all_picks(less, of);
        let f = super::chosen::with_each(var, of(var));
        assert(vars[vars.len() - 1] == var);
        assert(vars.contains(var));
        let j = choose|j: int| 0 <= j < of(var).len() && #[trigger] of(var)[j] == p[var];
        assert(p.dom().contains(var));
        assert(q.insert(var, p[var]) =~= p);
        assert(f(q)[j] == p);
        assert(f(q).contains(p));
        let n = choose|n: int| 0 <= n < before.len() && before[n] == q;
        assert(f(before[n]).contains(p));
        lemma_spread_has(before, f, p);
    }
}

/// A window joins the row of picks that give each variable one of its options there and that meet
/// the section.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_there(ctx: Pages, span: Span, p: Picks)
    requires
        groups_read(ctx.query).len() == 0,
        may_lack(ctx.query) == Set::<Text>::empty(),
        p.dom() == variables(ctx.query).to_set(),
        forall|v: Text| #[trigger]
            variables(ctx.query).contains(v) ==> options(ctx, v, keeps(ctx, Some(span))).contains(
                p[v],
            ),
        stands(ctx, member_of(ctx, p)),
    ensures
        joined(ctx, keeps(ctx, Some(span))).contains(member_of(ctx, p)),
        member_of(ctx, p).picks == p,
{
    hide(stands);
    hide(member_of);
    let query = ctx.query;
    let keep = keeps(ctx, Some(span));
    let m = member_of(ctx, p);
    assert(m.picks == p) by {
        reveal(member_of);
    }
    let vars = variables(query);
    super::members::lemma_variables_once(ctx);
    let of = |v: Text| options(ctx, v, keep);
    let all = picks_of(vars, of, may_lack(query));
    assert(all == super::chosen::all_picks(vars, of));
    lemma_picks_there(vars, of, p);
    let met = meeting(ctx, all);
    super::members::lemma_meeting(ctx, all);
    let hold = |q: Picks| stands(ctx, member_of(ctx, q));
    let make = |q: Picks| member_of(ctx, q);
    let at = choose|at: int| 0 <= at < all.len() && all[at] == p;
    all.lemma_filter_contains(hold, at);
    let i = choose|i: int| 0 <= i < all.filter(hold).len() && all.filter(hold)[i] == p;
    assert(met[i] == m);
    let unbeaten = |x: Member| !exists|i: int| 0 <= i < met.len() && extends(#[trigger] met[i], x);
    assert(unbeaten(m)) by {
        assert forall|i: int| 0 <= i < met.len() implies !extends(#[trigger] met[i], m) by {
            let q = all.filter(hold)[i];
            assert(met[i] == make(q));
            assert(all.contains(q)) by {
                all.lemma_filter_contains_rev(hold, q);
                assert(all.filter(hold).contains(q));
            }
            let s = choose|s: int| 0 <= s < all.len() && all[s] == q;
            super::chosen::lemma_picks_named(vars, of, s);
            assert(met[i].picks == q) by {
                reveal(member_of);
            }
            if extends(met[i], m) {
                let v = choose|v: Text|
                    !m.picks.contains_key(v) && #[trigger] met[i].picks.contains_key(v)
                        && met[i].picks.remove(v) == m.picks;
                assert(q.dom().contains(v));
                assert(vars.to_set().contains(v));
                assert(m.picks.dom().contains(v));
            }
        }
    }
    met.lemma_filter_contains(unbeaten, i);
    assert(joined(ctx, keep) == met.filter(unbeaten));
}

/// The window from 0 joins a row of each of the four events.
#[verifier::spinoff_prover]
proof fn lemma_member_there(ctx: Pages, n: int, host: Path, kind: Path, id: Path) -> (m: Member)
    requires
        is_example(ctx, host, kind, id),
        is_first(ctx),
        0 <= n < 4,
    ensures
        joined(ctx, keeps(ctx, Some(first_window()))).contains(m),
        m.picks.contains_key("e"@),
        m.picks["e"@].row == n,
{
    hide(is_lone_rule);
    hide(the_row);
    hide(stands);
    hide(member_of);
    let query = ctx.query;
    let keep = keeps(ctx, Some(first_window()));
    super::lone_rule::lemma_lone_rule(query, host, kind, id);
    lemma_one_variable(ctx);
    let e = "e"@;
    let bound = lemma_option_there(ctx, e, n);
    let p = only(e, bound);
    assert forall|v: Text| #[trigger] p.dom().contains(v) implies options(ctx, v, keep).contains(
        p[v],
    ) by {
        assert(v == e);
    }
    lemma_kept_choice(ctx, keep, p);
    lemma_stands(ctx, bound, host, kind, id);
    let vars = variables(query);
    assert(p.dom() =~= vars.to_set()) by {
        assert forall|v: Text| p.dom().contains(v) == vars.to_set().contains(v) by {
            assert(vars.contains(v) == (v == e));
        }
    }
    assert forall|v: Text| #[trigger] vars.contains(v) implies options(ctx, v, keep).contains(
        p[v],
    ) by {
        assert(v == e);
    }
    lemma_joined_there(ctx, first_window(), p);
    member_of(ctx, p)
}

/// The window from 0 joins four rows at least.
proof fn lemma_four(ctx: Pages, host: Path, kind: Path, id: Path)
    requires
        is_example(ctx, host, kind, id),
        is_first(ctx),
    ensures
        joined(ctx, keeps(ctx, Some(first_window()))).len() >= 4,
{
    hide(is_example);
    hide(is_first);
    hide(joined);
    let all = joined(ctx, keeps(ctx, Some(first_window())));
    let a = lemma_member_there(ctx, 0, host, kind, id);
    let b = lemma_member_there(ctx, 1, host, kind, id);
    let c = lemma_member_there(ctx, 2, host, kind, id);
    let d = lemma_member_there(ctx, 3, host, kind, id);
    let i = choose|i: int| 0 <= i < all.len() && all[i] == a;
    let j = choose|i: int| 0 <= i < all.len() && all[i] == b;
    let k = choose|i: int| 0 <= i < all.len() && all[i] == c;
    let l = choose|i: int| 0 <= i < all.len() && all[i] == d;
}

/// Rows with the address are one group.
pub(super) proof fn lemma_one_group(ctx: Pages, span: Span, members: Seq<Member>, ip: Text)
    requires
        !ctx.base.search,
        match_by(ctx.query).len() == 1,
        is_variable(match_by(ctx.query)[0], ip),
        members.len() > 0,
        forall|i: int|
            0 <= i < members.len() ==> (#[trigger] members[i]).held.values.contains_key(ip)
                && members[i].held.values[ip] == Value::Str(seq!['h']),
    ensures
        grouped(ctx, Some(span), members) == seq![the_group(span, members)],
    decreases members.len(),
{
    let m = members.last();
    let less = members.drop_last();
    let values = seq![Value::Str(seq!['h'])];
    assert(m == members[members.len() - 1]);
    assert(match_values(ctx, m) == Some(values)) by {
        let by = match_by(ctx.query);
        let found = Seq::new(by.len(), |i: int| match_value(ctx, m, by[i]));
        assert(found[0] == Some(Value::Str(seq!['h'])));
        assert(found.map_values(|v: Option<Value>| v->Some_0) =~= values);
    }
    assert(key_of(ctx, Some(span), m) == Some((the_key(span), values)));
    if less.len() == 0 {
        assert(grouped(ctx, Some(span), less) =~= Seq::empty());
        assert(seq![m] =~= members);
    } else {
        assert forall|i: int| 0 <= i < less.len() implies (
        #[trigger] less[i]).held.values.contains_key(ip) && less[i].held.values[ip]
            == Value::Str(seq!['h']) by {
            assert(less[i] == members[i]);
        }
        lemma_one_group(ctx, span, less, ip);
        let before = seq![the_group(span, less)];
        assert(less.push(m) =~= members);
        assert(before.drop_last().push(the_group(span, members)) =~= seq![
            the_group(span, members),
        ]);
    }
}

/// The window from 0 is one of the run's, and each other is the one that ends there.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_spans_two(ctx: Pages, m: means::Module, asked: Matched, v: Text)
    requires
        window_of(ctx.query) == Some(asked),
        asked.kind is Hop,
        asked.seconds == Some(300i64),
        ctx.base.env == the_env(m),
        variables(ctx.query).contains(v),
        forall|u: Text| #[trigger]
            variables(ctx.query).contains(u) ==> source_of(ctx, u) is Events,
        all_at_zero(ctx),
    ensures
        spans(ctx).contains(Some(first_window())),
        forall|s: Option<Span>| #[trigger]
            spans(ctx).contains(s) ==> s == Some(first_window()) || s == Some(before_window()),
{
    hide(the_env);
    let env = the_env(m);
    let size = nanos(300);
    lemma_lies(m, asked);
    super::spans::lemma_event_time(ctx, v, 0, 0);
    let all = all_intervals(ctx);
    let f = |at: (int, int)| hops(env, at.0, at.1, size, hop_step(env, 300), hop_origin(env));
    assert(spans_of(ctx, asked) == once(spread(all, f)));
    let i = choose|i: int| 0 <= i < all.len() && all[i] == (0int, 0int);
    let some = f(all[i]);
    assert(size == 300_000_000_000int);
    assert((0 - size - 0) / size == -1);
    assert((0int - 0) / size == 0);
    assert(some[1] == first_window());
    assert(some.contains(first_window()));
    lemma_spread_has(all, f, first_window());
    super::spans::lemma_once_has(spread(all, f), first_window());
    let found = spans_of(ctx, asked);
    let k = choose|k: int| 0 <= k < found.len() && found[k] == first_window();
    assert(spans(ctx)[k] == Some(first_window()));
    assert forall|s: Option<Span>| #[trigger] spans(ctx).contains(s) implies s == Some(
        first_window(),
    ) || s == Some(before_window()) by {
        let j = choose|j: int| 0 <= j < spans(ctx).len() && spans(ctx)[j] == s;
        assert(s == Some(found[j]));
        assert(found.contains(found[j]));
        lemma_span_two(ctx, m, asked, found[j]);
    }
}

/// Each name that is counted is as many as the group has.
proof fn lemma_count_named(ctx: Pages, members: Seq<Member>, names: Seq<Text>, name: Text)
    requires
        names.contains(name),
    ensures
        counts_of(ctx, members, names).dom().contains(name),
        counts_of(ctx, members, names)[name] == Value::Int(count_of(ctx, members, name) as int),
    decreases names.len(),
{
    broadcast use {vstd::set::group_set_lemmas, vstd::map::group_map_lemmas};

    let less = names.drop_last();
    if names.last() != name {
        let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
        assert(less[i] == name);
        lemma_count_named(ctx, members, less, name);
    }
}

/// Each row of a group with the event of a variable is counted by a `count` of a field of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_count_all(
    ctx: Pages,
    members: Seq<Member>,
    call: Call,
    id: Path,
    v: Value,
)
    requires
        call.name@ == "count"@,
        call.args@.len() == 1,
        call.args@[0].value matches Some(arg) && arg.is == Kind::Field(id),
        forall|i: int| 0 <= i < members.len() ==> (#[trigger] members[i]).picks.contains_key(id.of@),
        is_total(ctx, members, call, v),
    ensures
        v == Value::Int(members.len() as int),
{
    reveal_strlit("count");
    reveal_strlit("window.first");
    reveal_strlit("window.last");
    assert("count"@.len() == 5 && "window.first"@.len() == 12 && "window.last"@.len() == 11);
    let arg = call.args@[0].value->0;
    assert(argument(call, 0) == Some(arg));
    let p = |x: Member| counted(ctx, x, arg);
    assert forall|i: int| 0 <= i < members.len() implies p(#[trigger] members[i]) by {
        assert(uses(arg, false) =~= seq![Use { var: id.of@, path: Some(id), listed: false }]);
        let read = uses(arg, false).map_values(|u: Use| u.var);
        assert(read[0] == id.of@);
        assert(read.to_set().contains(id.of@));
        assert(reached_by(ctx.query, arg).contains(id.of@));
    }
    opentide_semantics::algebra::seqs::lemma_filter_all(members, p);
    assert(agg_column(ctx, members, Some(arg)).len() == members.len());
}

/// `$n` is what the first line of `outcome` counts: the two lines after it assign other names.
#[verifier::spinoff_prover]
proof fn lemma_held_n(q: Asked, query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
        q.totals.dom().contains(part_in(query.outcome@[0]).at),
    ensures
        assign_all(q, query.outcome@).contains_key("n"@),
        assign_all(q, query.outcome@)["n"@] == q.totals[part_in(query.outcome@[0]).at],
{
    hide(value_in);
    let lines = query.outcome@;
    let count = part_in(lines[0]);
    let n = q.totals[count.at];
    reveal_strlit("n");
    reveal_strlit("a");
    reveal_strlit("b");
    assert("a"@ != "n"@) by {
        assert("a"@[0] != "n"@[0]);
    }
    assert("b"@ != "n"@) by {
        assert("b"@[0] != "n"@[0]);
    }
    let one_line = lines.take(1);
    let two = lines.take(2);
    assert(one_line.drop_last() =~= Seq::empty());
    assert(two.drop_last() =~= one_line);
    assert(lines.drop_last() =~= two);
    assert(one_line.last() == lines[0] && two.last() == lines[1] && lines.last() == lines[2]);
    assert(assignment(lines[0]) == Some(("n"@, count)));
    assert(assignment(lines[1]) == Some(("a"@, part_in(lines[1]))));
    assert(assignment(lines[2]) == Some(("b"@, part_in(lines[2]))));
    assert(assign_all(q, one_line.drop_last()) == q.held);
    assert(value(Asked { held: q.held, ..q }, count, 0) == n) by {
        reveal(value_in);
    }
    assert(assign_all(q, one_line)["n"@] == n);
    assert(assign_all(q, two).contains_key("n"@) && assign_all(q, two)["n"@] == n);
}

/// `$e` holds of a group with a row that has the event.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_e_there(ctx: Pages, q: Asked, members: Seq<Member>, v: Text)
    requires
        variables(ctx.query).contains(v),
        forall|u: Text| #[trigger] variables(ctx.query).contains(u) ==> !is_table(u),
        countable(ctx.query).contains(v),
        members.len() > 0,
        members.last().picks.contains_key(v),
        q.counts == counts_of(ctx, members, countable(ctx.query)),
    ensures
        exists_named(q, v),
{
    hide(countable);
    lemma_count_named(ctx, members, countable(ctx.query), v);
    assert(is_table(table_var(v)));
    assert(count_of(ctx, members, v) == rows_met(members, v).len());
    assert(rows_met(members, v).contains(members.last().picks[v].row));
    if rows_met(members, v).len() == 0 {
        rows_met(members, v).lemma_len0_is_empty();
    }
}

/// A power of two is above nothing.
pub(super) proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// `$n > 3` holds where `$n` is 4 or more, and no total stands at its places.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_over_three(q: Asked, part: Part, at: ByteSpan, n: int)
    requires
        is_over(part, 3),
        stands_off(part, at),
        forall|a: ByteSpan| #[trigger] q.totals.contains_key(a) ==> a == at,
        !q.search,
        q.held.contains_key("n"@),
        q.held["n"@] == Value::Int(n),
        !q.typed.dom().contains("n"@),
        n >= 4,
    ensures
        test_holds(q, part, 1),
{
    if let Kind::Compare(left, _, right, _) = part.is {
        assert(children(part) =~= seq![*left, *right]);
        assert(children(part)[0] == *left && children(part)[1] == *right);
        assert(stands_off(*left, at));
        assert(stands_off(*right, at));
        assert(!q.totals.dom().contains(left.at));
        assert(!q.totals.dom().contains(right.at));
        assert(eaches(*left) =~= Seq::empty() && eaches(*right) =~= Seq::empty());
        assert(eaches_of(part) =~= Seq::empty());
        assert(value_in(q, *left, 2, None) == Value::Int(n));
        assert(value_in(q, *right, 2, None) == Value::Int(3));
        assert(ordered(Value::Int(n), Value::Int(3), Sign::Gt)) by {
            let unit = two_to(1074) as int;
            lemma_two_to_positive(1074);
            assert(n * unit > 3 * unit) by (nonlinear_arith)
                requires
                    n >= 4,
                    unit > 0,
            ;
            assert(key(Value::Int(n)) == Key::Number(n * unit));
            assert(key(Value::Int(3)) == Key::Number(3 * unit));
            assert(keys(Key::Number(n * unit), Key::Number(3 * unit)) is After);
        }
        assert(atom(q, part, 1, None));
        assert(tested(q, part, 1));
    }
}

/// `$e and $n > 3` is met by a group of four rows or more, whatever else it has.
#[verifier::spinoff_prover]
proof fn lemma_group_met(
    ctx: Pages,
    g: Group,
    totals: Map<ByteSpan, Value>,
    host: Path,
    kind: Path,
    id: Path,
)
    requires
        is_lone_rule(ctx.query, host, kind, id),
        !ctx.base.search,
        g.members.len() >= 4,
        forall|i: int|
            0 <= i < g.members.len() ==> (#[trigger] g.members[i]).picks.contains_key("e"@)
                && !g.members[i].held.typed.dom().contains("n"@),
        totals_fit(ctx, g.members, totals),
        forall|at: ByteSpan| #[trigger]
            totals.contains_key(at) ==> at == part_in(ctx.query.outcome@[0]).at,
    ensures
        condition_met(found_of(ctx, g, totals).asked, ctx.query.condition@),
{
    hide(is_lone_rule);
    hide(countable);
    hide(assign_all);
    hide(counts_of);
    hide(is_total);
    hide(test_holds);
    let query = ctx.query;
    let count = part_in(query.outcome@[0]);
    let members = g.members;
    super::lone_rule::lemma_lone_rule(query, host, kind, id);
    lemma_one_variable(ctx);
    let call = calls_of(query)[0].1;
    assert(counts_once(query) && countable(query).contains("e"@)) by {
        reveal(is_lone_rule);
    }
    assert(totals.contains_key(count.at) && is_total(ctx, members, call, totals[count.at]));
    assert(count.is == Kind::Call(call));
    assert(call.name@ == "count"@ && call.args@.len() == 1 && (call.args@[0].value matches Some(arg)
        && arg.is == Kind::Field(id)) && id.of@ == "e"@) by {
        reveal(is_lone_rule);
    }
    lemma_count_all(ctx, members, call, id, totals[count.at]);
    let q = group_asked(ctx, g, totals);
    lemma_held_n(q, query, host, kind, id);
    let asked = found_of(ctx, g, totals).asked;
    assert(asked == (Asked { held: assign_all(q, query.outcome@), ..q }));
    assert(members.last() == members[members.len() - 1]);
    assert(variables(query).contains("e"@));
    assert forall|u: Text| #[trigger] variables(query).contains(u) implies !is_table(u) by {
        reveal_strlit("e");
    }
    lemma_e_there(ctx, asked, members, "e"@);
    assert(!asked.typed.dom().contains("n"@)) by {
        assert(first_of(g) == members[0]);
    }
    let all = said(query.condition@[0]);
    assert(query.condition@.len() == 1 && query.condition@[0].says == Says::Part(all) && is_both(
        all,
    ) && stands_off(all, count.at)) by {
        reveal(is_lone_rule);
    }
    if let Kind::And(of) = all.is {
        let more = of@[1];
        assert(children(all) =~= of@);
        assert(children(all)[1] == more);
        assert(stands_off(more, count.at));
        assert(test_holds(asked, of@[0], 1)) by {
            reveal(test_holds);
        }
        lemma_over_three(asked, more, count.at, members.len() as int);
        assert forall|i: int| 0 <= i < of@.len() implies test_holds(
            asked,
            #[trigger] of@[i],
            1,
        ) by {
            assert(i == 0 || i == 1);
        }
        assert(test_holds(asked, all, 0)) by {
            reveal(test_holds);
        }
    }
    assert forall|i: int| 0 <= i < query.condition@.len() implies match (
    #[trigger] query.condition@[i]).says {
        Says::Part(part) => test_holds(asked, part, 0),
        _ => true,
    } by {
        assert(i == 0);
    }
}

/// Whether a joined row has an event of each variable and the address, and no type of `$n`.
pub(super) open spec fn is_row(ctx: Pages, m: Member, ip: Text) -> bool {
    &&& forall|v: Text| #[trigger] variables(ctx.query).contains(v) ==> m.picks.contains_key(v)
    &&& m.held.values.contains_key(ip)
    &&& m.held.values[ip] == Value::Str(seq!['h'])
    &&& !m.held.typed.dom().contains("n"@)
}

/// Whether the condition holds of every group of four such rows or more, whatever value its count
/// has.
pub(super) open spec fn meets_all(ctx: Pages, ip: Text) -> bool {
    forall|g: Group, totals: Map<ByteSpan, Value>|
        #![trigger totals_fit(ctx, g.members, totals)]
        g.members.len() >= 4 && (forall|i: int|
            0 <= i < g.members.len() ==> is_row(ctx, #[trigger] g.members[i], ip)) && totals_fit(
            ctx,
            g.members,
            totals,
        ) && (forall|at: ByteSpan| #[trigger]
            totals.contains_key(at) ==> at == part_in(ctx.query.outcome@[0]).at) ==> condition_met(
            found_of(ctx, g, totals).asked,
            ctx.query.condition@,
        )
}

/// Whether the pages of the run are those of a rule that counts four rows of the window from 0 and
/// meets its condition.
pub(super) open spec fn detects(
    ctx: Pages,
    m: means::Module,
    asked: Matched,
    ip: Text,
    v: Text,
) -> bool {
    let query = ctx.query;
    &&& is_first(ctx)
    &&& match_by(query).len() == 1 && is_variable(match_by(query)[0], ip)
    &&& counts_once(query) && calls_of(query)[0].1.name@ == "count"@
    &&& window_of(query) == Some(asked) && asked.kind is Hop && asked.seconds == Some(300i64)
    &&& ctx.base.env == the_env(m)
    &&& variables(query).contains(v)
    &&& forall|u: Text| #[trigger] variables(query).contains(u) ==> source_of(ctx, u) is Events
    &&& all_at_zero(ctx)
    &&& joined(ctx, keeps(ctx, Some(first_window()))).len() >= 4
    &&& forall|x: Member| #[trigger]
        joined(ctx, keeps(ctx, Some(first_window()))).contains(x) ==> is_row(ctx, x, ip)
    &&& joined(ctx, keeps(ctx, Some(before_window()))).len() == 0
    &&& meets_all(ctx, ip)
}

/// Whatever groups and values the pages take, the group of the window from 0 is one of them and
/// meets the condition.
#[verifier::spinoff_prover]
proof fn lemma_each_gives(
    ctx: Pages,
    m: means::Module,
    asked: Matched,
    ip: Text,
    v: Text,
    groups: Seq<Group>,
    totals: Seq<Map<ByteSpan, Value>>,
)
    requires
        detects(ctx, m, asked, ip, v),
        are_met(ctx, groups, totals),
    ensures
        met_by(ctx, groups, totals).len() > 0,
{
    hide(is_first);
    hide(the_env);
    hide(joined);
    hide(grouped);
    hide(condition_met);
    hide(found_of);
    hide(totals_fit);
    hide(is_row);
    hide(all_at_zero);
    let query = ctx.query;
    assert(!ctx.base.search) by {
        reveal(is_first);
    }
    let span = first_window();
    let of = choose|of: spec_fn(Option<Span>) -> Seq<Member>| #[trigger]
        orders(ctx, of) && are_groups_in(ctx, of, groups);
    lemma_spans_two(ctx, m, asked, v);
    let all = joined(ctx, keeps(ctx, Some(span)));
    let members = of(Some(span));
    assert(members.to_multiset() == all.to_multiset());
    members.to_multiset_ensures();
    all.to_multiset_ensures();
    assert(members.len() == all.len());
    assert forall|i: int| 0 <= i < members.len() implies is_row(ctx, #[trigger] members[i], ip) by {
        assert(members.contains(members[i]));
        assert(members.to_multiset().count(members[i]) > 0);
        assert(all.contains(members[i]));
    }
    assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).held.values.contains_key(
        ip,
    ) && members[i].held.values[ip] == Value::Str(seq!['h']) by {
        assert(is_row(ctx, members[i], ip));
        reveal(is_row);
    }
    lemma_one_group(ctx, span, members, ip);
    let g = the_group(span, members);
    assert(grouped(ctx, Some(span), of(Some(span)))[0] == g);
    assert(groups.contains(g));
    let n = choose|n: int| 0 <= n < groups.len() && groups[n] == g;
    assert(totals_fit(ctx, groups[n].members, totals[n]));
    let count = part_in(query.outcome@[0]);
    assert forall|at: ByteSpan| #[trigger] totals[n].contains_key(at) implies at == count.at by {
        assert(is_called_at(query, at)) by {
            reveal(totals_fit);
        }
        let i = choose|i: int|
            0 <= i < calls_of(query).len() && (#[trigger] calls_of(query)[i]).0 == at;
        assert(i == 0);
    }
    assert(totals_fit(ctx, g.members, totals[n]));
    assert(condition_met(found_of(ctx, g, totals[n]).asked, query.condition@));
    let found = found_by(ctx, groups, totals);
    let met = |f: Found| condition_met(f.asked, query.condition@);
    assert(found[n] == found_of(ctx, g, totals[n]));
    found.lemma_filter_contains(met, n);
    assert(met_by(ctx, groups, totals) == found.filter(met));
}

/// The pages of such a run give a detection.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_detects(ctx: Pages, m: means::Module, asked: Matched, ip: Text, v: Text)
    requires
        detects(ctx, m, asked, ip, v),
    ensures
        gives_some(ctx),
{
    hide(is_first);
    hide(the_env);
    hide(joined);
    hide(grouped);
    hide(condition_met);
    hide(found_of);
    hide(totals_fit);
    hide(is_row);
    hide(all_at_zero);
    hide(meets_all);
    let query = ctx.query;
    assert(!ctx.base.search) by {
        reveal(is_first);
    }
    let span = first_window();
    let members = joined(ctx, keeps(ctx, Some(span)));
    assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).held.values.contains_key(
        ip,
    ) && members[i].held.values[ip] == Value::Str(seq!['h']) by {
        assert(members.contains(members[i]));
        assert(is_row(ctx, members[i], ip));
        reveal(is_row);
    }
    lemma_one_group(ctx, span, members, ip);
    lemma_spans_two(ctx, m, asked, v);
    let g = the_group(span, members);
    let groups = seq![g];
    let of = |s: Option<Span>| joined(ctx, keeps(ctx, s));
    assert(are_groups_of(ctx, groups)) by {
        assert(orders(ctx, of));
        assert forall|n: int| 0 <= n < groups.len() implies has_pivot(ctx, #[trigger] groups[n])
            && exists|s: Option<Span>| #[trigger]
            spans(ctx).contains(s) && grouped(ctx, s, of(s)).contains(groups[n]) by {
            assert(grouped(ctx, Some(span), of(Some(span)))[0] == g);
            assert(spans(ctx).contains(Some(span)));
        }
        assert forall|s: Option<Span>, h: int|
            spans(ctx).contains(s) && 0 <= h < grouped(ctx, s, of(s)).len() implies groups.contains(
            #[trigger] grouped(ctx, s, of(s))[h],
        ) by {
            if s == Some(span) {
                assert(groups[0] == g);
            } else {
                assert(s == Some(before_window()));
                assert(of(s) =~= Seq::empty());
                assert(grouped(ctx, s, of(s)) =~= Seq::empty()) by {
                    reveal(grouped);
                }
            }
        }
        assert(are_groups_in(ctx, of, groups));
    }
    let count = part_in(query.outcome@[0]);
    let call = calls_of(query)[0].1;
    let total = Value::Int(agg_column(ctx, members, argument(call, 0)).len() as int);
    let one_total = Map::<ByteSpan, Value>::empty().insert(count.at, total);
    let totals = seq![one_total];
    assert(totals_fit(ctx, members, one_total)) by {
        reveal(totals_fit);
        reveal_strlit("count");
        reveal_strlit("window.first");
        reveal_strlit("window.last");
        assert("count"@.len() == 5 && "window.first"@.len() == 12 && "window.last"@.len() == 11);
        assert(count.is == Kind::Call(call));
        assert forall|i: int| 0 <= i < calls_of(query).len() implies one_total.contains_key(
            (#[trigger] calls_of(query)[i]).0,
        ) && is_total(ctx, members, calls_of(query)[i].1, one_total[calls_of(query)[i].0]) by {
            assert(i == 0);
        }
        assert forall|at: ByteSpan| #[trigger] one_total.contains_key(at) implies is_called_at(
            query,
            at,
        ) by {
            assert(calls_of(query)[0].0 == at);
        }
    }
    assert(are_met(ctx, groups, totals)) by {
        assert forall|n: int| 0 <= n < groups.len() implies totals_fit(
            ctx,
            (#[trigger] groups[n]).members,
            totals[n],
        ) by {
            assert(n == 0);
        }
    }
    assert forall|some: Seq<Group>, values: Seq<Map<ByteSpan, Value>>| #[trigger]
        are_met(ctx, some, values) implies met_by(ctx, some, values).len() > 0 by {
        lemma_each_gives(ctx, m, asked, ip, v, some, values);
    }
}

/// The pages give a detection.
#[verifier::spinoff_prover]
proof fn lemma_gives_some(
    ctx: Pages,
    m: means::Module,
    asked: Matched,
    host: Path,
    kind: Path,
    id: Path,
)
    requires
        is_example(ctx, host, kind, id),
        is_first(ctx),
        window_of(ctx.query) == Some(asked),
        asked.kind is Hop,
        asked.seconds == Some(300i64),
        ctx.base.env == the_env(m),
    ensures
        gives_some(ctx),
{
    hide(is_lone_rule);
    hide(the_row);
    hide(the_env);
    hide(joined);
    hide(grouped);
    hide(condition_met);
    hide(found_of);
    hide(totals_fit);
    let query = ctx.query;
    let ip = "ip"@;
    let v = "e"@;
    super::lone_rule::lemma_lone_rule(query, host, kind, id);
    assert(counts_once(query) && calls_of(query)[0].1.name@ == "count"@) by {
        reveal(is_lone_rule);
    }
    assert(variables(query).contains(v));
    assert forall|u: Text| #[trigger] variables(query).contains(u) implies source_of(ctx, u)
        is Events by {}
    let first = Some(first_window());
    lemma_four(ctx, host, kind, id);
    lemma_joined_are(ctx, first_window(), host, kind, id);
    assert forall|x: Member| #[trigger] joined(ctx, keeps(ctx, first)).contains(x) implies is_row(
        ctx,
        x,
        ip,
    ) by {
        assert forall|u: Text| #[trigger] variables(query).contains(u) implies x.picks.contains_key(
            u,
        ) by {
            assert(u == v);
        }
    }
    let before = joined(ctx, keeps(ctx, Some(before_window())));
    assert(before.len() == 0) by {
        lemma_joined_are(ctx, before_window(), host, kind, id);
        if before.len() > 0 {
            assert(before.contains(before[0]));
            assert(!meets(before_window(), 0, 0));
        }
    }
    assert(meets_all(ctx, ip)) by {
        assert forall|g: Group, totals: Map<ByteSpan, Value>|
            #![trigger totals_fit(ctx, g.members, totals)]
            g.members.len() >= 4 && (forall|i: int|
                0 <= i < g.members.len() ==> is_row(ctx, #[trigger] g.members[i], ip))
                && totals_fit(ctx, g.members, totals) && (forall|at: ByteSpan| #[trigger]
                totals.contains_key(at) ==> at == part_in(
                query.outcome@[0],
            ).at) implies condition_met(found_of(ctx, g, totals).asked, query.condition@) by {
            assert forall|i: int| 0 <= i < g.members.len() implies (
            #[trigger] g.members[i]).picks.contains_key(v) && !g.members[i].held.typed.dom().contains(
                "n"@,
            ) by {
                assert(is_row(ctx, g.members[i], ip));
            }
            lemma_group_met(ctx, g, totals, host, kind, id);
        }
    }
    lemma_detects(ctx, m, asked, ip, v);
}

// ---- The theorem of the run
/// The pages of that run are a rule's, with no stage, by the first reading of all that is open.
proof fn lemma_first_pages(m: means::Module, source: Text, query: Query)
    ensures
        is_first(the_pages(m, source, query, product(query))),
        the_pages(m, source, query, product(query)).base.env == the_env(m),
{
    hide(the_row);
    lemma_data(m, product(query));
    assert forall|name: Text| !#[trigger] second(the_env(m), name) by {}
}

/// A run of four events gives the rule all that the theorem asks of it, and a detection, by any
/// module and any text.
pub(super) proof fn lemma_some_run(
    m: means::Module,
    source: Text,
    query: Query,
    asked: Matched,
    host: Path,
    kind: Path,
    id: Path,
) -> (r: (Pages, World, Lie))
    requires
        is_lone_rule(query, host, kind, id),
        is_named(host, "principal"@, "hostname"@),
        is_named(kind, "metadata"@, "product_name"@),
        is_named(id, "metadata"@, "product_log_id"@),
        window_of(query) == Some(asked),
        schema_told(host, kind, id),
    ensures
        r.0.query == query,
        r.0.base.query == source,
        r.1.module == m,
        r.0.data.events.len() == 4,
        gives_some(r.0),
        is_lone_run(r.0, asked, r.1, r.2, host, kind, id),
{
    hide(is_example);
    hide(run_gives);
    hide(events_read);
    hide(rows_told);
    hide(values_typed);
    hide(zeros_typed);
    hide(is_first);
    hide(gives_some);
    hide(the_env);
    hide(the_row);
    hide(is_lone_rule);
    let ctx = the_pages(m, source, query, product(query));
    let w = the_world(m, product(query));
    let lie = the_lie();
    lemma_is_example(m, source, query, host, kind, id);
    lemma_events_read(ctx, host, kind, id);
    lemma_rows_told(ctx, host, kind, id);
    lemma_typed(ctx, host, kind, id);
    lemma_gives(m, source, query, asked, host, kind, id);
    lemma_first_pages(m, source, query);
    assert(ctx.data.events.len() == 4) by {
        reveal(is_example);
    }
    assert(asked.kind is Hop && asked.seconds == Some(300i64)) by {
        reveal(is_lone_rule);
    }
    lemma_gives_some(ctx, m, asked, host, kind, id);
    (ctx, w, lie)
}

} // verus!
