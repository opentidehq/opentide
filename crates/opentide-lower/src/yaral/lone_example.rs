//! There is a rule and a run that meet what the theorem of `yaral::lone_answers` asks.
//!
//! `lone_answers::lemma_lone_answers` holds of a text that is read as the rule of
//! `yaral::lone_rule`, for each run that gives it what it asks. A theorem that asks what nothing
//! meets says nothing, so here is such a query ([`lone`]), as the reader makes one, and such a run
//! ([`lemma_some_run`]). The run has one event with the three fields, and its environment answers
//! each open value and each box.
//!
//! What is asked of the schema ([`schema_told`]) is that the three fields are texts and are not
//! repeated. The schema is the catalogue's and no proof reads it: a test does
//! (`catalogue::tests::the_fields_of_the_example_are_texts`).
//!
//! Only code that Verus alone reads: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Ask, Env, Event, Pick, Reply, Run, RunId, Tuple};
use opentide_semantics::formed::{admits, an_answer, blank, may_answer, nowhere, vouched};
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::{World, time_or_missing};
use opentide_semantics::module::{self as means, Predicate};
use opentide_semantics::nodes::{event_row, fits_name, named, source, stored};
use opentide_semantics::text::fits;
use opentide_semantics::value::{
    Record, Text, Value, below, column, holds, one, place, value_at, with,
};
use opentide_semantics::words::{Clock, Edges};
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
use super::lone_answers::{has_time, host_is_text};
use super::lone_fed::{event_read, events_read, run_read, shaped_at, starts_fit};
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

/// Whether a path is these two names.
pub(super) open spec fn is_named(path: Path, a: Text, b: Text) -> bool {
    path.known && path.of@ == "e"@ && steps_of(path) == seq![Step::Name(a), Step::Name(b)]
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
proof fn lemma_off(part: Part, off: ByteSpan)
    requires
        part.at != off,
        forall|i: int|
            0 <= i < children(part).len() ==> stands_off(#[trigger] children(part)[i], off),
    ensures
        stands_off(part, off),
{
}

/// So does a part with nothing under it.
proof fn lemma_leaf_off(part: Part, off: ByteSpan)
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
proof fn lemma_reader_names()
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
proof fn lemma_words()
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

/// A field `a.b` of `$e` is a plain field where the two are names of the example.
#[verifier::spinoff_prover]
proof fn lemma_plain_field(path: Path, a: Text, b: Text)
    requires
        path.known,
        path.of@ == "e"@,
        path.steps@.len() == 2,
        path.steps@[0] matches Raw::Name(x) && x@ == a,
        path.steps@[1] matches Raw::Name(y) && y@ == b,
        a == "principal"@ || a == "metadata"@,
        b == "hostname"@ || b == "product_name"@ || b == "product_log_id"@,
    ensures
        is_field(path),
        is_named(path, a, b),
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
spec fn column_of(a: Text, b: Text) -> Text {
    a + seq!['.'] + b
}

spec fn host_column() -> Text {
    column_of("principal"@, "hostname"@)
}

spec fn kind_column() -> Text {
    column_of("metadata"@, "product_name"@)
}

spec fn id_column() -> Text {
    column_of("metadata"@, "product_log_id"@)
}

/// Whether each column of a record is a text or a time.
spec fn is_flat(r: Record) -> bool {
    forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).1 is Str || r[i].1 is Time
}

/// Whether a value is the record, or a text, a time or nothing.
spec fn is_low(v: Value, r: Record) -> bool {
    v == Value::Map(r) || v is Str || v is Time || v is Missing
}

/// The three fields of the event.
spec fn stored_fields() -> Record {
    seq![
        (host_column(), Value::Str(seq!['h'])),
        (kind_column(), Value::Str("opentide"@)),
        (id_column(), Value::Str(seq!['i'])),
    ]
}

spec fn the_event() -> Event {
    Event { id: seq!['1'], source: "events"@, time: 0, arrived: 0, fields: stored_fields() }
}

spec fn the_row() -> Record {
    event_row(the_event())
}

spec fn the_env(m: means::Module) -> Env {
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

spec fn the_run() -> Run {
    Run {
        id: RunId::Nth(0),
        now: 0,
        start: None,
        end: None,
        edges: Edges::RightOpen,
        events: seq![the_event()],
        started_by: None,
    }
}

spec fn the_world(m: means::Module) -> World {
    World { module: m, env: the_env(m), run: the_run(), left: 0 }
}

spec fn the_pages(m: means::Module, source: Text, query: Query) -> Pages {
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
        data: data_of(the_env(m), the_run()),
        query,
    }
}

spec fn the_lie() -> Lie {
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
proof fn lemma_stored()
    ensures
        stored(stored_fields()) == stored_fields(),
        is_flat(stored_fields()),
{
    reveal_with_fuel(Seq::filter, 4);
    assert(stored(stored_fields()) =~= stored_fields());
}

/// The three fields are each under its own name, and under no other.
#[verifier::spinoff_prover]
proof fn lemma_fields()
    ensures
        value_at(stored_fields(), host_column()) == Value::Str(seq!['h']),
        value_at(stored_fields(), kind_column()) == Value::Str("opentide"@),
        value_at(stored_fields(), id_column()) == Value::Str(seq!['i']),
        holds(stored_fields(), host_column()),
        holds(stored_fields(), kind_column()),
        holds(stored_fields(), id_column()),
        forall|c: Text| #[trigger]
            holds(stored_fields(), c) ==> c == host_column() || c == kind_column() || c
                == id_column(),
{
    lemma_columns();
    let r = stored_fields();
    reveal_with_fuel(place, 4);
    assert(r.drop_last().drop_last().drop_last() =~= Seq::empty());
    assert(host_column() != kind_column() && host_column() != id_column() && kind_column()
        != id_column());
}

/// What the row of the event has.
#[verifier::spinoff_prover]
proof fn lemma_row()
    ensures
        is_flat(the_row()),
        value_at(the_row(), host_column()) == Value::Str(seq!['h']),
        value_at(the_row(), kind_column()) == Value::Str("opentide"@),
        value_at(the_row(), id_column()) == Value::Str(seq!['i']),
        holds(the_row(), host_column()),
        holds(the_row(), kind_column()),
        holds(the_row(), id_column()),
        value_at(the_row(), "$time"@) == Value::Time(0),
        value_at(the_row(), "$id"@) == Value::Str(seq!['1']),
        forall|c: Text| #[trigger]
            holds(the_row(), c) ==> c == host_column() || c == kind_column() || c == id_column()
                || c == "$time"@ || c == "$arrived"@ || c == "$id"@ || c == "$source"@,
{
    hide(stored_fields);
    lemma_stored();
    lemma_fields();
    lemma_columns();
    let v = the_event();
    let a = stored_fields();
    let b = with(a, "$time"@, Value::Time(0));
    let c = with(b, "$arrived"@, Value::Time(0));
    let d = with(c, "$id"@, Value::Str(v.id));
    let e = with(d, "$source"@, Value::Str(v.source));
    assert(the_row() == e);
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
    assert forall|n: Text| #[trigger] holds(the_row(), n) implies n == host_column() || n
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
proof fn lemma_event_read()
    ensures
        event_read(the_row()),
{
    hide(the_row);
    hide(shaped_at);
    lemma_row();
    lemma_columns();
    let e = the_row();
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

/// The run has that one event, at the time 0.
#[verifier::spinoff_prover]
proof fn lemma_data(m: means::Module)
    ensures
        data_of(the_env(m), the_run()).events.len() == 1,
        data_of(the_env(m), the_run()).events[0].record == the_row(),
        data_of(the_env(m), the_run()).events[0].time == Some(0int),
        data_of(the_env(m), the_run()).stages == Map::<Text, Seq<Source>>::empty(),
{
    lemma_row();
    reveal_with_fuel(Seq::filter, 2);
    let run = the_run();
    let names = seq!["events"@];
    reveal_strlit("events");
    assert(names[0] == the_event().source);
    assert(named(names, the_event().source)) by {
        assert("events"@[0] != '-' && "events"@[0] != '*');
        assert("events"@ =~= seq!['e', 'v', 'e', 'n', 't', 's']);
        assert(fits_name(names[0], the_event().source)) by {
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
    assert(run.events.drop_last() =~= Seq::<Event>::empty());
    assert(one(time_or_missing(run.start)) is Missing && one(time_or_missing(run.end)) is Missing);
    assert(table =~= seq![Tuple { row: the_row(), behind: Set::empty().insert(the_event().id) }]);
}

// ---- What is read of the event
/// Whether a variable is the event of the run.
spec fn is_there(of: Seen) -> bool {
    of.from is Events && of.event == the_row() && of.there
}

/// A field of the schema that is a text reads the column of the event.
#[verifier::spinoff_prover]
proof fn lemma_value(q: Asked, path: Path, a: Text, b: Text, text: Text)
    requires
        is_field(path),
        is_named(path, a, b),
        a == "principal"@ || a == "metadata"@,
        b == "hostname"@ || b == "product_name"@ || b == "product_log_id"@,
        typed_after(start(Root::Udm), steps_of(path)) is Text,
        !repeats(start(Root::Udm), steps_of(path)),
        is_there(seen_by(q, "e"@)),
        value_at(the_row(), column_of(a, b)) == Value::Str(text),
        holds(the_row(), column_of(a, b)),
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

/// A choice that has `$e` has the event of the run for it.
#[verifier::spinoff_prover]
proof fn lemma_choice(ctx: Pages, p: Picks)
    requires
        is_choice(ctx, p),
        p.contains_key("e"@),
        source_of(ctx, "e"@) is Events,
        ctx.data.events.len() == 1,
        ctx.data.events[0].record == the_row(),
    ensures
        is_there(meant_seen(ctx, "e"@, p)),
{
    hide(the_row);
    let b = p["e"@];
    assert(p.dom().contains("e"@));
    assert(options_of(ctx, any_row())("e"@).contains(b));
    super::by_pivot::lemma_option_row(ctx, "e"@, any_row(), b);
}

/// What such a choice is asked with has that event.
proof fn lemma_asked(ctx: Pages, p: Picks, groups: Copy, held: Held)
    requires
        is_there(meant_seen(ctx, "e"@, p)),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == "e"@,
        groups == Map::<Seq<Text>, nat>::empty(),
    ensures
        is_there(seen_by(asked_at(ctx, p, groups, held), "e"@)),
{
    let vars = variables(ctx.query);
    assert(vars.contains("e"@));
    assert(vars.contains(vars.last()));
}

// ---- The conjuncts
/// What the rule's lines of `events` and the values of its placeholder read.
#[verifier::spinoff_prover]
proof fn lemma_field_read(
    ctx: Pages,
    p: Picks,
    held: Held,
    path: Path,
    a: Text,
    b: Text,
    text: Text,
)
    requires
        is_field(path),
        is_named(path, a, b),
        a == "principal"@ || a == "metadata"@,
        b == "hostname"@ || b == "product_name"@ || b == "product_log_id"@,
        typed_after(start(Root::Udm), steps_of(path)) is Text,
        !repeats(start(Root::Udm), steps_of(path)),
        is_there(meant_seen(ctx, "e"@, p)),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == "e"@,
        value_at(the_row(), column_of(a, b)) == Value::Str(text),
        holds(the_row(), column_of(a, b)),
    ensures
        ({
            let q = asked_at(ctx, p, Map::empty(), held);
            &&& field_value(q, path) == Value::Str(text)
            &&& path_type(q, path) is Text
            &&& own_column(From::Events, steps_of(path)) is None
            &&& is_there(seen_by(q, "e"@))
        }),
{
    hide(the_row);
    hide(asked_at);
    lemma_asked(ctx, p, Map::empty(), held);
    lemma_value(asked_at(ctx, p, Map::empty(), held), path, a, b, text);
}

/// What the pages are known to be.
spec fn is_example(ctx: Pages, host: Path, kind: Path, id: Path) -> bool {
    &&& is_lone_rule(ctx.query, host, kind, id)
    &&& is_named(host, "principal"@, "hostname"@)
    &&& is_named(kind, "metadata"@, "product_name"@)
    &&& is_named(id, "metadata"@, "product_log_id"@)
    &&& schema_told(host, kind, id)
    &&& source_of(ctx, "e"@) is Events
    &&& ctx.data.events.len() == 1
    &&& ctx.data.events[0].record == the_row()
    &&& ctx.data.events[0].time == Some(0int)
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
    lemma_row();
    super::lone_rule::lemma_lone_rule(ctx.query, host, kind, id);
    lemma_choice(ctx, p);
    lemma_field_read(ctx, p, none_held(), host, "principal"@, "hostname"@, seq!['h']);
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
    lemma_event_read();
    assert(ctx.data.events.len() == 1 && ctx.data.events[0].record == the_row()) by {
        reveal(is_example);
    }
    assert forall|b: Bound| #[trigger] is_choice(ctx, only("e"@, b)) implies all_given(
        ctx,
        only("e"@, b),
    ) && lines_valued(ctx, "e"@, b) by {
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
    lemma_row();
    lemma_choice(ctx, p);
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
            lemma_field_read(ctx, p, none_held(), host, "principal"@, "hostname"@, seq!['h']);
        } else {
            lemma_field_read(ctx, p, none_held(), kind, "metadata"@, "product_name"@, "opentide"@);
        }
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

/// What the placeholders hold: the address alone, a text.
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
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(path_type);
    let none = Map::<Seq<Text>, nat>::empty();
    lemma_row();
    lemma_choice(ctx, p);
    lemma_field_read(ctx, p, none_held(), host, "principal"@, "hostname"@, seq!['h']);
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
    lemma_row();
    lemma_choice(ctx, p);
    lemma_bound(ctx, p, host, kind, id);
    let held = bindings(ctx, p, Map::empty());
    lemma_field_read(ctx, p, held, id, "metadata"@, "product_log_id"@, seq!['i']);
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
proof fn lemma_windows(ctx: Pages, m: means::Module, asked: Matched)
    requires
        window_of(ctx.query) == Some(asked),
        asked.kind is Hop,
        asked.seconds == Some(300i64),
        ctx.base.env == the_env(m),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == "e"@,
        source_of(ctx, "e"@) is Events,
        ctx.data.events.len() == 1,
        ctx.data.events[0].time == Some(0int),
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
        lemma_span_fits(ctx, m, asked, all[k]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lies(m: means::Module, asked: Matched)
    requires
        asked.kind is Hop,
        asked.seconds == Some(300i64),
    ensures
        lies(the_env(m), asked, the_lie()),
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
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == "e"@,
        source_of(ctx, "e"@) is Events,
        ctx.data.events.len() == 1,
        ctx.data.events[0].time == Some(0int),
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
    assert(rows.drop_last() =~= Seq::empty());
    assert(intervals(ctx, "e"@, Seq::empty()) =~= Seq::empty());
    assert(intervals(ctx, "e"@, rows) =~= seq![(0int, 0int)]) by {
        reveal_with_fuel(intervals, 2);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_span_fits(ctx: Pages, m: means::Module, asked: Matched, s: Span)
    requires
        asked.kind is Hop,
        asked.seconds == Some(300i64),
        ctx.base.env == the_env(m),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == "e"@,
        source_of(ctx, "e"@) is Events,
        ctx.data.events.len() == 1,
        ctx.data.events[0].time == Some(0int),
        spans_of(ctx, asked).contains(s),
    ensures
        fits(s.end),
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
}

/// The environment is admitted, and answers each box and each open value.
#[verifier::spinoff_prover]
proof fn lemma_run_read(m: means::Module, source: Text, query: Query)
    requires
        data_of(the_env(m), the_run()).stages == Map::<Text, Seq<Source>>::empty(),
    ensures
        run_read(the_pages(m, source, query), the_world(m)),
        !second(the_env(m), "yaral:same_event"@),
{
    lemma_admitted(m);
    let q = the_pages(m, source, query).base;
    let w = the_world(m);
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
        is_example(the_pages(m, source, query), host, kind, id),
{
    hide(is_lone_rule);
    hide(the_row);
    hide(the_env);
    let ctx = the_pages(m, source, query);
    lemma_data(m);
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
        is_example(the_pages(m, source, query), host, kind, id),
        events_read(the_pages(m, source, query), "e"@),
        rows_told(the_pages(m, source, query), id),
        values_typed(the_pages(m, source, query)),
    ensures
        run_gives(the_pages(m, source, query), asked, the_world(m), the_lie(), id),
        has_time(the_pages(m, source, query)),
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
    let ctx = the_pages(m, source, query);
    super::lone_rule::lemma_lone_rule(query, host, kind, id);
    lemma_data(m);
    lemma_windows(ctx, m, asked);
    lemma_run_read(m, source, query);
    assert(has_time(ctx)) by {
        assert(ctx.data.events[0].time is Some);
    }
    assert(nanos(300) <= i64::MAX);
}

/// A run of one event gives the rule all that the theorem asks of it, by any module and any text.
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
        r.0.data.events.len() == 1,
        host_is_text(host),
        run_gives(r.0, asked, r.1, r.2, id),
        has_time(r.0),
        zeros_typed(r.0),
        !second(r.0.base.env, "yaral:same_event"@),
{
    hide(is_example);
    hide(run_gives);
    hide(events_read);
    hide(rows_told);
    hide(values_typed);
    hide(zeros_typed);
    let ctx = the_pages(m, source, query);
    let w = the_world(m);
    let lie = the_lie();
    lemma_is_example(m, source, query, host, kind, id);
    lemma_events_read(ctx, host, kind, id);
    lemma_rows_told(ctx, host, kind, id);
    lemma_typed(ctx, host, kind, id);
    lemma_gives(m, source, query, asked, host, kind, id);
    (ctx, w, lie)
}

} // verus!
