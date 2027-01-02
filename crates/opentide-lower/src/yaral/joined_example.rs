//! There is a rule of two joined events and a run that meet what the theorem of
//! `yaral::joined_answers` asks.
//!
//! `joined_answers::lemma_joined_answers` holds of a text that is read as the rule of two events, for
//! each run that gives it what it asks. A theorem that asks what nothing meets says nothing, so here
//! is such a query ([`joined`]), as the reader makes one but that several parts are at one place,
//! and such a run ([`lemma_some_joined_run`]): the one of `yaral::lone_example`, one row with the
//! three fields that is stored four times, in an environment that answers each open value and each
//! box. There two variables may be one event, so the pages give a detection of sixteen rows, one for
//! each choice of the two events (`lone_example::gives_some`). What is shown of them is that there
//! are four at least.
//!
//! Only code that Verus alone reads: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value, key, one};
use opentide_yaral::reading::{
    Argument, Call, Kind, Matched as Clause, Part, Path, Query, Says, Sign, Window as Matched,
    WindowKind,
};
use vstd::prelude::*;

use super::example::{
    compared, field, line, lemma_rule_lists, lemma_rule_read, of_events, variable,
};
use super::joined_answers::is_joined_run;
use super::joined_met::{gives_one, gives_text, is_event_field, is_joined_rule, joined_gives};
use super::laid_fits::is_single;
use super::laid_lines::{has_field, lines_valued};
use super::lone_answers::{has_time, host_is_text};
use super::lone_example::{
    all_at_zero, before_window, column_of, detects, first_window, gives_some, has_names,
    host_column, id_column, is_first, is_row, is_there, kind_column, lemma_choice, lemma_count_all,
    lemma_data, lemma_detects, lemma_e_there, lemma_event_read,
    lemma_field_read, lemma_joined_there, lemma_kept_choice, lemma_leaf_off, lemma_off,
    lemma_option_there, lemma_over_three, lemma_plain_field, lemma_row, lemma_run_read,
    lemma_sides_field, lemma_windows, lemma_words, meets_all, schema_told, the_env, the_lie,
    the_pages, the_row, the_world,
};
use super::lone_fed::{events_read, own_given, run_read, starts_fit};
use super::lone_rule::counts_once;
use super::meaning::asked::{Asked, From, Root};
use super::meaning::fields::{field_value, looked, own_column, record, seen, steps_of};
use super::meaning::stages::after::{first_of, found_of, group_asked};
use super::meaning::stages::conditions::{
    condition_met, countable, counts_of, may_lack,
};
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::{Source, is_zero};
use super::meaning::stages::events::{
    Bound, Ctx as Pages, Held, Member, Picks, apart, asked_at, asked_of, assigned, bind_lines,
    bind_rounds, bind_ways, bindings, joined as joined_rows, known, lines_hold, meeting, none_held, options,
    picks_of, present, ready, rows_of, seen as meant_seen, source_of, times_fit,
};
use super::meaning::stages::groups::{
    Group, Span, filters_zero, keeps, meets, nanos, passes_zero, spans, window_of,
};
use super::meaning::stages::outcomes::{
    assign_all, assignment, calls_of, is_total, totals_fit,
};
use super::meaning::stages::reads::{
    is_table, match_by, named as reading_names, once, reads_root, sides, uses, variables,
};
use super::meaning::{
    atom, eaches, eaches_of, exists_named, holds as test_holds, tested, typing as meant_typing,
    value as meant_value,
    value_in,
};
use super::members::{member_of, stands};
use super::ordinary::{is_choice, only};
use super::parts::{children, lemma_preorder, preorders};
use super::plans::ends_there;
use super::query::Root0;
use super::rule_asked::{
    is_rule_of_two, lemma_rule_denies, lemma_rule_names, lemma_rule_requires, names_told, said,
};
use super::rule_met::{is_over, stands_off};
use super::shown::{is_variable, part_in};
use super::sourced::{Want, lemma_root_read, sources_plain};
use super::spans::{Lie, lies};
use super::stood::{bare_ask, defined, defines, given_by, is_line, lemma_defined, line_at, type_by};
use super::zero::is_typed;
use super::zeroed::{path_of as path_in, typed_line, values_typed, zeros_typed};
use crate::told::second;

verus! {

/// Whether the fields of the rule are those of the example.
pub(super) open spec fn are_named(a: Path, b: Path, login: Path, id: Path) -> bool {
    &&& has_names(a, "principal"@, "hostname"@)
    &&& has_names(b, "principal"@, "hostname"@)
    &&& has_names(login, "metadata"@, "product_name"@)
    &&& has_names(id, "metadata"@, "product_log_id"@)
}

/// The field that a part is.
spec fn path_of(part: Part) -> Path {
    match part.is {
        Kind::Field(path) => path,
        _ => arbitrary(),
    }
}

/// The rule of two events that share `$ip`, with the count at a place of its own.
fn joined() -> (r: Query)
    ensures
        exists|a: Path, b: Path, login: Path, id: Path| #[trigger]
            is_joined_rule(r, a, b, login, id, "ip"@) && are_named(a, b, login, id),
{
    let count_at = ByteSpan { start: 0, end: 1 };
    let at = ByteSpan { start: 1, end: 2 };
    let first = field("e1", "principal", "hostname", at);
    let other = field("e2", "principal", "hostname", at);
    let kind = field("e1", "metadata", "product_name", at);
    let counted = field("e1", "metadata", "product_log_id", at);
    let ghost (a, b, login, id) = (path_of(first), path_of(other), path_of(kind), path_of(counted));
    proof {
        reveal_strlit("e1");
        reveal_strlit("e2");
        lemma_plain_field(a, "principal"@, "hostname"@);
        lemma_plain_field(b, "principal"@, "hostname"@);
        lemma_plain_field(login, "metadata"@, "product_name"@);
        lemma_plain_field(id, "metadata"@, "product_log_id"@);
    }
    let text = Part { at, is: Kind::Text(vec!["opentide".to_owned()]) };
    let events =
        vec![
        line(at, compared(first, Sign::Eq, variable("ip", at), at)),
        line(at, compared(other, Sign::Eq, variable("ip", at), at)),
        line(at, compared(kind, Sign::Eq, text, at)),
    ];
    let window = Matched { at, seconds: Some(300), kind: WindowKind::Hop };
    let matched = vec![Clause { at, by: vec![variable("ip", at)], window: Some(window) }];
    let arg = Argument { at, name: None, value: Some(counted), value_at: Some(at) };
    let call = Call { name: "count".to_owned(), args: vec![arg], nocase: false };
    let count = Part { at: count_at, is: Kind::Call(call) };
    let outcome = vec![line(at, compared(variable("n", at), Sign::Eq, count, at))];
    let three = Part { at, is: Kind::Int(3) };
    let n = variable("n", at);
    let ghost (left, right) = (n, three);
    let more = compared(n, Sign::Gt, three, at);
    let (x, y) = (variable("e1", at), variable("e2", at));
    let ghost (c, d, e) = (x, y, more);
    let all = Part { at, is: Kind::And(vec![x, y, more]) };
    let ghost whole = all;
    proof {
        lemma_leaf_off(left, count_at);
        lemma_leaf_off(right, count_at);
        assert(children(e) =~= seq![left, right]);
        lemma_off(e, count_at);
        lemma_leaf_off(c, count_at);
        lemma_leaf_off(d, count_at);
        assert(children(whole) =~= seq![c, d, e]);
        lemma_off(whole, count_at);
    }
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
        reveal_strlit("e1");
        reveal_strlit("e2");
        reveal_strlit("n");
        reveal_strlit("ip");
        reveal_strlit("window_start");
        reveal_strlit("window_end");
        assert("e1"@[1] != "e2"@[1]);
        assert("ip"@[0] != "e1"@[0] && "ip"@[0] != "e2"@[0]);
        assert("n"@.len() == 1 && "ip"@.len() == 2);
        assert(names_told(a, b, "ip"@));
        assert(!is_table("e1"@) && !is_table("e2"@));
        assert(window_of(r) == Some(window));
        assert(match_by(r).len() == 1);
        assert(ends_there(r));
        assert(is_rule_of_two(r, a, b, login, id, "ip"@));
        assert(is_joined_rule(r, a, b, login, id, "ip"@));
    }
    r
}

// ---- The pages of the run
/// The text that the rule's third line compares the product's name with: the first of its
/// readings, which the run's environment takes.
spec fn compared_to(query: Query) -> Text {
    match line_at(query, 2).is {
        Kind::Compare(_, _, right, _) => match right.is {
            Kind::Text(texts) => texts@[0]@,
            _ => arbitrary(),
        },
        _ => arbitrary(),
    }
}

/// What is known of the pages of that run.
spec fn is_example(ctx: Pages, a: Path, b: Path, login: Path, id: Path, ip: Text) -> bool {
    &&& is_joined_rule(ctx.query, a, b, login, id, ip)
    &&& are_named(a, b, login, id)
    &&& schema_told(a, login, id)
    &&& source_of(ctx, a.of@) is Events && source_of(ctx, b.of@) is Events
    &&& ctx.data.events.len() == 4
    &&& forall|k: int|
        0 <= k < ctx.data.events.len() ==> (#[trigger] ctx.data.events[k]).record == the_row(
            compared_to(ctx.query),
        )
    &&& all_at_zero(ctx)
    &&& ctx.data.stages == Map::<Text, Seq<Source>>::empty()
    &&& is_first(ctx)
    &&& forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == a.of@ || v == b.of@
    &&& forall|i: int, x: Text| #[trigger]
        defines(ctx.query, i, x) <==> (i == 0 || i == 1) && x == ip
    &&& defined(line_at(ctx.query, 0)) == Some((ip, a))
    &&& defined(line_at(ctx.query, 1)) == Some((ip, b))
    &&& counts_once(ctx.query) && calls_of(ctx.query)[0].1.name@ == "count"@
    &&& countable(ctx.query).contains(a.of@) && countable(ctx.query).contains(b.of@)
}

/// The variables of the rule are `$e1` and `$e2`, which `#` may count, and its one aggregate is
/// the whole of its line.
#[verifier::spinoff_prover]
proof fn lemma_query(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_joined_rule(query, a, b, login, id, ip),
    ensures
        forall|v: Text| #[trigger] variables(query).contains(v) <==> v == a.of@ || v == b.of@,
        may_lack(query) == Set::<Text>::empty(),
        groups_read(query).len() == 0,
        countable(query).contains(a.of@),
        countable(query).contains(b.of@),
        counts_once(query) && calls_of(query)[0].1.name@ == "count"@,
        forall|i: int, x: Text| #[trigger]
            defines(query, i, x) <==> (i == 0 || i == 1) && x == ip,
        match_by(query).len() == 1 && is_variable(match_by(query)[0], ip),
{
    assert(is_rule_of_two(query, a, b, login, id, ip) && names_told(a, b, ip) && !is_table(a.of@)
        && !is_table(b.of@));
    lemma_rule_requires(query, a, b, login, id, ip);
    lemma_rule_names(query, a, b, login, id, ip);
    lemma_rule_lists(query, a, b, login, id, ip);
    super::read_vars::lemma_names_variables(query, a.of@);
    super::read_vars::lemma_names_variables(query, b.of@);
    lemma_rule_denies(query, a, b, login, id, ip);
    lemma_counted(query, a.of@);
    lemma_counted(query, b.of@);
    assert forall|i: int, x: Text| #[trigger] defines(query, i, x) <==> (i == 0 || i == 1) && x
        == ip by {
        assert(defined(line_at(query, 2)) is None);
        assert(query.events@.len() == 3);
    }
}

/// An event variable of the rule is one that `#` may count.
proof fn lemma_counted(query: Query, v: Text)
    requires
        variables(query).contains(v),
        !is_table(v),
    ensures
        countable(query).contains(v),
{
    let vars = variables(query).map_values(
        |v: Text|
            if is_table(v) {
                v.skip(1)
            } else {
                v
            },
    );
    let placeholders = super::meaning::stages::reads::parts_of(query.events@).map_values(
        |p: Part| reading_names(p),
    ).flatten();
    let k = choose|k: int| 0 <= k < variables(query).len() && variables(query)[k] == v;
    assert(vars[k] == v);
    assert((vars + placeholders)[k] == v);
    super::spans::lemma_once_has(vars + placeholders, v);
}

/// So the events of both variables are events, where no stage stands before the query.
#[verifier::spinoff_prover]
proof fn lemma_sources(ctx: Pages, a: Path, b: Path, login: Path, id: Path, ip: Text, v: Text)
    requires
        is_joined_rule(ctx.query, a, b, login, id, ip),
        ctx.data.stages == Map::<Text, Seq<Source>>::empty(),
        v == a.of@ || v == b.of@,
    ensures
        source_of(ctx, v) is Events,
{
    let query = ctx.query;
    assert(is_rule_of_two(query, a, b, login, id, ip) && !is_table(v) && of_events(a) && of_events(b)
        && of_events(login) && of_events(id));
    lemma_rule_lists(query, a, b, login, id, ip);
    super::example::lemma_rule_sources(query, a, b, login, id, ip);
    assert(query.matched@.len() == 1);
    lemma_root_read(query, v);
    lemma_rule_read(query, a, b, login, id, ip, Want::From(v, Root0::Graph));
    lemma_rule_read(query, a, b, login, id, ip, Want::From(v, Root0::Detection));
    assert(ctx.data.stages.dom() =~= Set::<Text>::empty());
}

/// The pages of that run are those of the example.
#[verifier::spinoff_prover]
proof fn lemma_is_example(
    m: means::Module,
    source: Text,
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_rule(query, a, b, login, id, ip),
        are_named(a, b, login, id),
        schema_told(a, login, id),
    ensures
        is_example(the_pages(m, source, query, compared_to(query)), a, b, login, id, ip),
{
    hide(the_row);
    hide(the_env);
    let t = compared_to(query);
    let ctx = the_pages(m, source, query, t);
    lemma_data(m, t);
    lemma_query(query, a, b, login, id, ip);
    lemma_sources(ctx, a, b, login, id, ip, a.of@);
    lemma_sources(ctx, a, b, login, id, ip, b.of@);
    assert(is_first(ctx)) by {
        reveal(the_env);
        assert forall|name: Text| !#[trigger] second(the_env(m), name) by {}
    }
    assert(all_at_zero(ctx));
    assert(is_rule_of_two(query, a, b, login, id, ip));
}

// ---- What is read of the event
/// A choice that has the variable of a field of the address has the address there.
#[verifier::spinoff_prover]
proof fn lemma_host(
    ctx: Pages,
    p: Picks,
    held: Held,
    path: Path,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        path == a || path == b,
        is_choice(ctx, p),
        p.contains_key(path.of@),
    ensures
        ({
            let q = asked_at(ctx, p, Map::empty(), held);
            &&& field_value(q, path) == Value::Str(seq!['h'])
            &&& path_type_is_text(q, path)
            &&& own_column(From::Events, steps_of(path)) is None
            &&& is_there(seen(q, path.of@), compared_to(ctx.query))
        }),
{
    hide(the_row);
    hide(asked_at);
    let t = compared_to(ctx.query);
    lemma_row(t);
    assert(variables(ctx.query).contains(path.of@));
    assert(source_of(ctx, path.of@) is Events);
    lemma_choice(ctx, p, path.of@, t);
    assert(steps_of(path) == steps_of(a));
    lemma_field_read(ctx, p, held, path, "principal"@, "hostname"@, seq!['h'], t);
}

/// Whether the schema says that a path of the example is a text.
spec fn path_type_is_text(q: Asked, path: Path) -> bool {
    super::meaning::fields::path_type(q, path) is Text
}

/// A choice that has the variable of the field that is compared, or of the counted one, has its
/// value there.
#[verifier::spinoff_prover]
proof fn lemma_other(
    ctx: Pages,
    p: Picks,
    held: Held,
    path: Path,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        path == login || path == id,
        is_choice(ctx, p),
        p.contains_key(path.of@),
    ensures
        ({
            let q = asked_at(ctx, p, Map::empty(), held);
            &&& field_value(q, path) == Value::Str(
                if path == login {
                    compared_to(ctx.query)
                } else {
                    seq!['i']
                },
            )
            &&& own_column(From::Events, steps_of(path)) is None
        }),
{
    hide(the_row);
    hide(asked_at);
    let t = compared_to(ctx.query);
    lemma_row(t);
    assert(path.of@ == a.of@) by {
        assert(is_rule_of_two(ctx.query, a, b, login, id, ip));
    }
    assert(variables(ctx.query).contains(path.of@));
    lemma_choice(ctx, p, path.of@, t);
    if path == login {
        lemma_field_read(ctx, p, held, path, "metadata"@, "product_name"@, t, t);
    } else {
        lemma_field_read(ctx, p, held, path, "metadata"@, "product_log_id"@, seq!['i'], t);
    }
}

/// The value that a line of `$ip` gives is the address, a text.
#[verifier::spinoff_prover]
proof fn lemma_given(
    ctx: Pages,
    p: Picks,
    i: int,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        i == 0 || i == 1,
        is_choice(ctx, p),
        p.contains_key(
            if i == 0 {
                a.of@
            } else {
                b.of@
            },
        ),
    ensures
        given_by(ctx, p, i) == Value::Str(seq!['h']),
        type_by(ctx, p, i) is Text,
        path_in(ctx.query, i) == if i == 0 {
            a
        } else {
            b
        },
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    let path = if i == 0 {
        a
    } else {
        b
    };
    assert(defined(line_at(ctx.query, i)) == Some((ip, path)));
    lemma_host(ctx, p, none_held(), path, a, b, login, id, ip);
}

/// The lines of `events` read each field of a variable as one value of the event.
#[verifier::spinoff_prover]
proof fn lemma_lines_valued(
    ctx: Pages,
    b0: Bound,
    v: Text,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        v == a.of@ || v == b.of@,
        is_choice(ctx, only(v, b0)),
    ensures
        lines_valued(ctx, v, b0),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    let p = only(v, b0);
    assert forall|e: int, path: Path|
        #![trigger has_field(line_at(ctx.query, e), path)]
        is_line(ctx.query, e) && has_field(line_at(ctx.query, e), path) && path.of@ == v implies {
        let q = bare_ask(ctx, p);
        &&& super::compare::single(field_value(q, path))
        &&& own_column(From::Events, steps_of(path)) matches Some(name) ==> !(looked(
            record(seen(q, v)),
            name,
        ) is Missing)
    } by {
        lemma_line_field(ctx.query, e, path, a, b, login, id, ip);
        assert(p.contains_key(path.of@));
        if path == login {
            lemma_other(ctx, p, none_held(), login, a, b, login, id, ip);
        } else {
            lemma_host(ctx, p, none_held(), path, a, b, login, id, ip);
        }
    }
}

/// The lines of `events` read the two addresses and the field that is compared.
#[verifier::spinoff_prover]
proof fn lemma_line_field(
    query: Query,
    e: int,
    path: Path,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        is_line(query, e),
        has_field(line_at(query, e), path),
    ensures
        path == a || path == b || path == login,
{
    assert(query.events@.len() == 3);
    assert(e == 0 || e == 1 || e == 2);
    let part = line_at(query, e);
    if e < 2 {
        lemma_defined(part);
    }
    if let Kind::Compare(x, _, y, _) = part.is {
        assert(children(*x) =~= Seq::empty());
        assert(children(*y) =~= Seq::empty());
        lemma_sides_field(part, path);
    }
}

/// The events of the run are read as the theorem asks, for either variable.
#[verifier::spinoff_prover]
proof fn lemma_events_read(
    ctx: Pages,
    v: Text,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        v == a.of@ || v == b.of@,
    ensures
        events_read(ctx, v),
{
    hide(is_example);
    hide(super::lone_fed::event_read);
    hide(the_row);
    let t = compared_to(ctx.query);
    lemma_event_read(t);
    assert forall|k: int| 0 <= k < ctx.data.events.len() implies (
    #[trigger] ctx.data.events[k]).record == the_row(t) by {
        reveal(is_example);
    }
    assert forall|b0: Bound| #[trigger] is_choice(ctx, only(v, b0)) implies own_given(ctx, v, b0)
        && lines_valued(ctx, v, b0) by {
        lemma_own_given(ctx, b0, v, a, b, login, id, ip);
        lemma_lines_valued(ctx, b0, v, a, b, login, id, ip);
    }
}

/// An event has a value of each field of it that gives `$ip` one.
#[verifier::spinoff_prover]
proof fn lemma_own_given(
    ctx: Pages,
    b0: Bound,
    v: Text,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        v == a.of@ || v == b.of@,
        is_choice(ctx, only(v, b0)),
    ensures
        own_given(ctx, v, b0),
{
    hide(the_row);
    hide(given_by);
    assert forall|i: int, x: Text| #[trigger]
        defines(ctx.query, i, x) && defined(line_at(ctx.query, i))->Some_0.1.of@ == v implies !(one(
        given_by(ctx, only(v, b0), i),
    ) is Missing) by {
        assert(i == 0 || i == 1);
        assert(only(v, b0).contains_key(v));
        lemma_given(ctx, only(v, b0), i, a, b, login, id, ip);
    }
}

/// Each event has a text in each address, and one value of the field that is counted.
#[verifier::spinoff_prover]
proof fn lemma_gives_fields(ctx: Pages, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_example(ctx, a, b, login, id, ip),
    ensures
        gives_text(ctx, a),
        gives_text(ctx, b),
        gives_one(ctx, id),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    assert forall|b0: Bound| #[trigger] is_choice(ctx, only(a.of@, b0)) implies field_value(
        bare_ask(ctx, only(a.of@, b0)),
        a,
    ) is Str by {
        assert(only(a.of@, b0).contains_key(a.of@));
        lemma_host(ctx, only(a.of@, b0), none_held(), a, a, b, login, id, ip);
    }
    assert forall|b0: Bound| #[trigger] is_choice(ctx, only(b.of@, b0)) implies field_value(
        bare_ask(ctx, only(b.of@, b0)),
        b,
    ) is Str by {
        assert(only(b.of@, b0).contains_key(b.of@));
        lemma_host(ctx, only(b.of@, b0), none_held(), b, a, b, login, id, ip);
    }
    assert forall|b0: Bound| #[trigger] is_choice(ctx, only(id.of@, b0)) implies {
        let q = bare_ask(ctx, only(id.of@, b0));
        &&& !(field_value(q, id) is Missing)
        &&& one(field_value(q, id)) == field_value(q, id)
        &&& own_column(From::Events, steps_of(id)) matches Some(name) ==> !(looked(
            record(seen(q, id.of@)),
            name,
        ) is Missing)
    } by {
        assert(only(id.of@, b0).contains_key(id.of@));
        lemma_other(ctx, only(id.of@, b0), none_held(), id, a, b, login, id, ip);
        assert(id != login) by {
            lemma_words();
            assert(steps_of(id)[1] != steps_of(login)[1]);
        }
    }
}

/// A field of the placeholder has the type that the schema says.
#[verifier::spinoff_prover]
proof fn lemma_typed(ctx: Pages, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_example(ctx, a, b, login, id, ip),
    ensures
        values_typed(ctx),
        zeros_typed(ctx),
{
    hide(is_example);
    hide(given_by);
    hide(type_by);
    assert forall|y: Text, k: int, p: Picks|
        #![trigger defines(ctx.query, k, y), is_choice(ctx, p)]
        defines(ctx.query, k, y) && is_choice(ctx, p) && p.contains_key(
            path_in(ctx.query, k).of@,
        ) implies !(given_by(ctx, p, k) is List) && ((exists|j: int|
        j != k && #[trigger] defines(ctx.query, j, y)) ==> is_typed(
        given_by(ctx, p, k),
        type_by(ctx, p, k),
    )) by {
        lemma_line_typed(ctx, p, k, y, a, b, login, id, ip);
    }
    assert forall|y: Text, k: int, p: Picks|
        #![trigger typed_line(ctx, p, k, y)]
        typed_line(ctx, p, k, y) && is_choice(ctx, p) implies is_typed(
        given_by(ctx, p, k),
        type_by(ctx, p, k),
    ) by {
        lemma_line_typed(ctx, p, k, y, a, b, login, id, ip);
    }
}

/// A line of `$ip` gives a text that the schema types as one.
#[verifier::spinoff_prover]
proof fn lemma_line_typed(
    ctx: Pages,
    p: Picks,
    k: int,
    y: Text,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        defines(ctx.query, k, y),
        is_choice(ctx, p),
        p.contains_key(path_in(ctx.query, k).of@),
    ensures
        given_by(ctx, p, k) is Str,
        type_by(ctx, p, k) is Text,
{
    hide(given_by);
    hide(type_by);
    hide(the_row);
    assert(k == 0 || k == 1);
    assert(defined(line_at(ctx.query, 0)) == Some((ip, a)));
    assert(defined(line_at(ctx.query, 1)) == Some((ip, b)));
    lemma_given(ctx, p, k, a, b, login, id, ip);
}

/// The run gives the rule all that is asked of a run.
#[verifier::spinoff_prover]
proof fn lemma_gives(
    m: means::Module,
    source: Text,
    query: Query,
    asked: Matched,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        window_of(query) == Some(asked),
        is_example(the_pages(m, source, query, compared_to(query)), a, b, login, id, ip),
    ensures
        joined_gives(
            the_pages(m, source, query, compared_to(query)),
            asked,
            the_world(m, compared_to(query)),
            the_lie(),
            a,
            b,
            id,
        ),
        has_time(the_pages(m, source, query, compared_to(query))),
        zeros_typed(the_pages(m, source, query, compared_to(query))),
        !second(the_env(m), "yaral:same_event"@),
{
    hide(is_example);
    hide(the_row);
    hide(the_env);
    hide(events_read);
    hide(values_typed);
    hide(zeros_typed);
    hide(gives_text);
    hide(gives_one);
    hide(run_read);
    hide(super::ruled::ends_fit);
    hide(starts_fit);
    hide(lies);
    let t = compared_to(query);
    let ctx = the_pages(m, source, query, t);
    lemma_data(m, t);
    assert(ctx.data.events.len() == 4 && all_at_zero(ctx) && source_of(ctx, a.of@) is Events
        && source_of(ctx, b.of@) is Events && asked.kind is Hop && asked.seconds == Some(300i64))
        by {
        reveal(is_example);
    }
    assert forall|v: Text| #[trigger] variables(ctx.query).contains(v) implies source_of(ctx, v)
        is Events by {
        reveal(is_example);
    }
    lemma_events_read(ctx, a.of@, a, b, login, id, ip);
    lemma_events_read(ctx, b.of@, a, b, login, id, ip);
    lemma_gives_fields(ctx, a, b, login, id, ip);
    lemma_typed(ctx, a, b, login, id, ip);
    lemma_windows(ctx, m, asked);
    lemma_run_read(m, source, query, t);
    assert(has_time(ctx)) by {
        assert(ctx.data.events[0].time is Some) by {
            reveal(all_at_zero);
        }
    }
    assert(!second(the_env(m), "yaral:same_event"@)) by {
        reveal(the_env);
    }
    assert(nanos(300) <= i64::MAX);
}

// ---- The detection
/// What the placeholders hold: the address alone, a text that the first line gives.
#[verifier::spinoff_prover]
proof fn lemma_bound(ctx: Pages, p: Picks, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_example(ctx, a, b, login, id, ip),
        is_choice(ctx, p),
        p.contains_key(a.of@),
        p.contains_key(b.of@),
    ensures
        bindings(ctx, p, Map::empty()).values.contains_key(ip),
        bindings(ctx, p, Map::empty()).values[ip] == Value::Str(seq!['h']),
        !bindings(ctx, p, Map::empty()).typed.dom().contains("n"@),
        bindings(ctx, p, Map::empty()).typed.dom().contains(ip),
        bindings(ctx, p, Map::empty()).typed[ip] is Text,
        bindings(ctx, p, Map::empty()).by.contains(0),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(super::meaning::fields::path_type);
    let none = Map::<Seq<Text>, nat>::empty();
    lemma_host(ctx, p, none_held(), a, a, b, login, id, ip);
    let first = line_at(ctx.query, 0);
    let second_line = line_at(ctx.query, 1);
    let third = line_at(ctx.query, 2);
    assert(defined(first) == Some((ip, a)) && defined(second_line) == Some((ip, b)));
    lemma_defined(first);
    lemma_defined(second_line);
    assert(ctx.query.events@.len() == 3);
    let ways = sides(first);
    let other = ways[0].1;
    assert(sides(third) =~= Seq::empty()) by {
        assert(is_rule_of_two(ctx.query, a, b, login, id, ip));
        if let Kind::Compare(x, _, y, _) = third.is {
            assert(x.is is Field && y.is is Text);
        }
    }
    assert(present(p, uses(other, false)));
    assert(known(none_held(), reading_names(other)));
    assert(ready(p, none_held(), other));
    let q = asked_at(ctx, p, none, none_held());
    let typed = super::meaning::fields::path_type(q, a);
    assert(meant_value(q, other, 0) == field_value(q, a) && meant_typing(q, other) == typed) by {
        reveal(asked_at);
        super::stood::lemma_field_worth(q, other, a, 0);
    }
    let then = assigned(none_held(), ip, Value::Str(seq!['h']), typed, 0);
    assert(bind_ways(ctx, p, none, none_held(), 0, ways) == then);
    assert(ways.skip(1) =~= Seq::empty());
    assert(bind_ways(ctx, p, none, then, 0, ways) == then) by {
        reveal_with_fuel(bind_ways, 2);
    }
    assert(sides(second_line).skip(1) =~= Seq::empty());
    assert(bind_ways(ctx, p, none, then, 1, sides(second_line)) == then) by {
        reveal_with_fuel(bind_ways, 2);
    }
    assert(bind_ways(ctx, p, none, then, 2, sides(third)) == then);
    assert(bind_lines(ctx, p, none, none_held(), 3) == then) by {
        reveal_with_fuel(bind_lines, 4);
    }
    assert(bind_lines(ctx, p, none, then, 3) == then) by {
        reveal_with_fuel(bind_lines, 4);
    }
    assert(bind_rounds(ctx, p, none, 3) == then) by {
        reveal_with_fuel(bind_rounds, 4);
    }
    assert(ip != "n"@) by {
        assert(names_told(a, b, ip));
    }
}

/// The lines of `events` hold of two events, and the values are all right for the join.
#[verifier::spinoff_prover]
proof fn lemma_stands(ctx: Pages, p: Picks, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_example(ctx, a, b, login, id, ip),
        is_choice(ctx, p),
        p.contains_key(a.of@),
        p.contains_key(b.of@),
    ensures
        stands(ctx, member_of(ctx, p)),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(bindings);
    let query = ctx.query;
    lemma_bound(ctx, p, a, b, login, id, ip);
    let member = member_of(ctx, p);
    assert(member.picks != Map::<Text, Bound>::empty());
    assert(!second(ctx.base.env, "yaral:same_event"@));
    assert(apart(ctx, p));
    assert(lines_hold(ctx, member)) by {
        lemma_second_holds(ctx, p, a, b, login, id, ip);
        lemma_third_holds(ctx, p, a, b, login, id, ip);
        assert(query.events@.len() == 3) by {
            assert(is_rule_of_two(query, a, b, login, id, ip));
        }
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
            assert(i == 0 || i == 1 || i == 2);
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
        let by = match_by(query);
        assert(by.len() == 1 && is_variable(by[0], ip)) by {
            assert(is_rule_of_two(query, a, b, login, id, ip));
        }
        assert forall|i: int| 0 <= i < by.len() implies match (#[trigger] by[i]).is {
            Kind::Variable(x) => filters_zero(ctx, x@) && member.held.values.contains_key(x@)
                ==> !is_zero(
                member.held.values[x@],
                if member.held.typed.contains_key(x@) {
                    member.held.typed[x@]
                } else {
                    super::meaning::asked::untyped()
                },
            ),
            _ => true,
        } by {
            assert(i == 0);
        }
    }
}

/// `$e2.principal.hostname = $ip` holds of the events.
#[verifier::spinoff_prover]
proof fn lemma_second_holds(
    ctx: Pages,
    p: Picks,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        is_choice(ctx, p),
        p.contains_key(a.of@),
        p.contains_key(b.of@),
    ensures
        test_holds(asked_of(ctx, member_of(ctx, p)), line_at(ctx.query, 1), 0),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(bindings);
    let h = seq!['h'];
    let held = bindings(ctx, p, Map::empty());
    lemma_bound(ctx, p, a, b, login, id, ip);
    lemma_host(ctx, p, held, b, a, b, login, id, ip);
    let q = asked_of(ctx, member_of(ctx, p));
    assert(q == asked_at(ctx, p, Map::empty(), held));
    assert(q.totals == Map::<ByteSpan, Value>::empty() && !q.grouped && q.env == ctx.base.env
        && q.held == held.values) by {
        reveal(asked_at);
    }
    assert(!second(ctx.base.env, "yaral:string_escape"@));
    let part = line_at(ctx.query, 1);
    assert(defined(part) == Some((ip, b)));
    lemma_defined(part);
    assert(names_told(a, b, ip) && !is_table(b.of@));
    if let Kind::Compare(left, sign, right, nocase) = part.is {
        assert(sign is Eq && !nocase);
        assert(eaches(*left) =~= Seq::empty() && eaches(*right) =~= Seq::empty());
        assert(value_in(q, *left, 1, None) == Value::Str(h)) by {
            lemma_words();
        }
        assert(value_in(q, *right, 1, None) == Value::Str(h));
        assert(eaches_of(part) =~= Seq::empty());
        assert(atom(q, part, 0, None));
        assert(tested(q, part, 0));
    }
}

/// `$e1.metadata.product_name = "..."` holds of the events.
#[verifier::spinoff_prover]
proof fn lemma_third_holds(
    ctx: Pages,
    p: Picks,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        is_choice(ctx, p),
        p.contains_key(a.of@),
    ensures
        test_holds(asked_of(ctx, member_of(ctx, p)), line_at(ctx.query, 2), 0),
{
    hide(the_row);
    hide(asked_at);
    hide(field_value);
    hide(bindings);
    let t = compared_to(ctx.query);
    let held = bindings(ctx, p, Map::empty());
    assert(is_rule_of_two(ctx.query, a, b, login, id, ip));
    lemma_other(ctx, p, held, login, a, b, login, id, ip);
    let q = asked_of(ctx, member_of(ctx, p));
    assert(q == asked_at(ctx, p, Map::empty(), held));
    assert(q.totals == Map::<ByteSpan, Value>::empty() && !q.grouped && q.env == ctx.base.env) by {
        reveal(asked_at);
    }
    assert(!second(ctx.base.env, "yaral:string_escape"@));
    let part = line_at(ctx.query, 2);
    if let Kind::Compare(left, sign, right, nocase) = part.is {
        assert(sign is Eq && !nocase);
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

/// Each joined row of a window has both events and the address, and the window meets 0.
#[verifier::spinoff_prover]
proof fn lemma_joined_are(
    ctx: Pages,
    span: Span,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
    ensures
        forall|x: Member| #[trigger]
            joined_rows(ctx, keeps(ctx, Some(span))).contains(x) ==> is_row(ctx, x, ip) && meets(
                span,
                0,
                0,
            ),
{
    hide(is_example);
    hide(joined_rows);
    let keep = keeps(ctx, Some(span));
    assert forall|x: Member| #[trigger] joined_rows(ctx, keep).contains(x) implies is_row(ctx, x, ip)
        && meets(span, 0, 0) by {
        lemma_row_is(ctx, span, x, a, b, login, id, ip);
    }
}

/// The same of one such row.
#[verifier::spinoff_prover]
proof fn lemma_row_is(
    ctx: Pages,
    span: Span,
    x: Member,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        joined_rows(ctx, keeps(ctx, Some(span))).contains(x),
    ensures
        is_row(ctx, x, ip),
        meets(span, 0, 0),
{
    hide(the_row);
    hide(bindings);
    hide(stands);
    let query = ctx.query;
    let keep = keeps(ctx, Some(span));
    lemma_query(query, a, b, login, id, ip);
    let (vars, of) = (variables(query), |v: Text| options(ctx, v, keep));
    let all = picks_of(vars, of, may_lack(query));
    assert(all == super::chosen::all_picks(vars, of));
    let met = meeting(ctx, all);
    super::members::lemma_meeting(ctx, all);
    let hold = |q: Picks| stands(ctx, member_of(ctx, q));
    let make = |q: Picks| member_of(ctx, q);
    let unbeaten = |y: Member|
        !exists|i: int|
            0 <= i < met.len() && super::meaning::stages::events::extends(#[trigger] met[i], y);
    assert(joined_rows(ctx, keep) == met.filter(unbeaten));
    met.lemma_filter_contains_rev(unbeaten, x);
    let i = choose|i: int| 0 <= i < met.len() && met[i] == x;
    let q = all.filter(hold)[i];
    assert(x == make(q));
    assert(all.filter(hold).contains(q));
    all.lemma_filter_contains_rev(hold, q);
    let s = choose|s: int| 0 <= s < all.len() && all[s] == q;
    super::chosen::lemma_picks_named(vars, of, s);
    assert(x.picks == q && x.held == bindings(ctx, q, Map::empty()));
    assert(variables(query).contains(a.of@) && variables(query).contains(b.of@));
    assert(vars.to_set().contains(a.of@) && vars.to_set().contains(b.of@));
    assert(q.contains_key(a.of@) && q.contains_key(b.of@));
    assert forall|v: Text| #[trigger] q.dom().contains(v) implies options(ctx, v, keep).contains(
        q[v],
    ) by {
        assert(vars.to_set().contains(v));
        assert(vars.contains(v));
        assert(of(v).contains(q[v]));
    }
    lemma_kept_choice(ctx, keep, q);
    lemma_bound(ctx, q, a, b, login, id, ip);
    assert forall|v: Text| #[trigger] variables(query).contains(v) implies x.picks.contains_key(
        v,
    ) by {
        assert(vars.to_set().contains(v));
    }
    assert(q.dom().contains(a.of@));
    assert(options(ctx, a.of@, keep).contains(q[a.of@]));
    super::by_pivot::lemma_option_row(ctx, a.of@, keep, q[a.of@]);
    assert(source_of(ctx, a.of@) is Events) by {
        reveal(is_example);
    }
    assert(ctx.data.events[q[a.of@].row as int].time == Some(0int)) by {
        reveal(is_example);
        reveal(all_at_zero);
    }
}

/// The window from 0 joins a row of each of the four events with the first.
#[verifier::spinoff_prover]
proof fn lemma_member_there(
    ctx: Pages,
    n: int,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
) -> (x: Member)
    requires
        is_example(ctx, a, b, login, id, ip),
        0 <= n < 4,
    ensures
        joined_rows(ctx, keeps(ctx, Some(first_window()))).contains(x),
        x.picks.contains_key(a.of@),
        x.picks[a.of@].row == n,
{
    hide(the_row);
    hide(stands);
    hide(member_of);
    let query = ctx.query;
    let keep = keeps(ctx, Some(first_window()));
    lemma_query(query, a, b, login, id, ip);
    let (u, v) = (a.of@, b.of@);
    assert(u != v) by {
        assert(is_rule_of_two(query, a, b, login, id, ip));
    }
    let first = lemma_option_there(ctx, u, n);
    let other = lemma_option_there(ctx, v, 0);
    let p = only(u, first).insert(v, other);
    assert(p.contains_key(u) && p.contains_key(v) && p[u] == first && p[v] == other);
    assert forall|w: Text| #[trigger] p.dom().contains(w) implies options(ctx, w, keep).contains(
        p[w],
    ) by {
        assert(w == u || w == v);
    }
    lemma_kept_choice(ctx, keep, p);
    lemma_stands(ctx, p, a, b, login, id, ip);
    let vars = variables(query);
    assert(p.dom() =~= vars.to_set()) by {
        assert forall|w: Text| p.dom().contains(w) == vars.to_set().contains(w) by {
            assert(vars.contains(w) == (w == u || w == v));
        }
    }
    assert forall|w: Text| #[trigger] vars.contains(w) implies options(ctx, w, keep).contains(
        p[w],
    ) by {
        assert(w == u || w == v);
    }
    lemma_joined_there(ctx, first_window(), p);
    member_of(ctx, p)
}

/// The window from 0 joins four rows at least.
proof fn lemma_four(ctx: Pages, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_example(ctx, a, b, login, id, ip),
    ensures
        joined_rows(ctx, keeps(ctx, Some(first_window()))).len() >= 4,
{
    hide(is_example);
    hide(joined_rows);
    let all = joined_rows(ctx, keeps(ctx, Some(first_window())));
    let w = lemma_member_there(ctx, 0, a, b, login, id, ip);
    let x = lemma_member_there(ctx, 1, a, b, login, id, ip);
    let y = lemma_member_there(ctx, 2, a, b, login, id, ip);
    let z = lemma_member_there(ctx, 3, a, b, login, id, ip);
    let i = choose|i: int| 0 <= i < all.len() && all[i] == w;
    let j = choose|i: int| 0 <= i < all.len() && all[i] == x;
    let k = choose|i: int| 0 <= i < all.len() && all[i] == y;
    let l = choose|i: int| 0 <= i < all.len() && all[i] == z;
}

/// `$e1 and $e2 and $n > 3` is met by a group of four rows or more, whatever else it has.
#[verifier::spinoff_prover]
proof fn lemma_group_met(
    ctx: Pages,
    g: Group,
    totals: Map<ByteSpan, Value>,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        g.members.len() >= 4,
        forall|i: int| 0 <= i < g.members.len() ==> is_row(ctx, #[trigger] g.members[i], ip),
        totals_fit(ctx, g.members, totals),
        forall|at: ByteSpan| #[trigger]
            totals.contains_key(at) ==> at == part_in(ctx.query.outcome@[0]).at,
    ensures
        condition_met(found_of(ctx, g, totals).asked, ctx.query.condition@),
{
    hide(countable);
    hide(assign_all);
    hide(counts_of);
    hide(is_total);
    hide(test_holds);
    let query = ctx.query;
    let count = part_in(query.outcome@[0]);
    let members = g.members;
    let (u, v) = (a.of@, b.of@);
    assert(is_rule_of_two(query, a, b, login, id, ip) && !is_table(u) && !is_table(v));
    assert(variables(query).contains(u) && variables(query).contains(v));
    let call = calls_of(query)[0].1;
    assert(totals.contains_key(count.at) && is_total(ctx, members, call, totals[count.at]));
    assert(count.is == Kind::Call(call));
    assert(call.args@.len() == 1 && (call.args@[0].value matches Some(arg) && arg.is == Kind::Field(
        id,
    )) && id.of@ == u);
    assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).picks.contains_key(
        id.of@,
    ) by {
        assert(is_row(ctx, members[i], ip));
    }
    lemma_count_all(ctx, members, call, id, totals[count.at]);
    let q = group_asked(ctx, g, totals);
    lemma_held_n(q, query, a, b, login, id, ip);
    let asked = found_of(ctx, g, totals).asked;
    assert(asked == (Asked { held: assign_all(q, query.outcome@), ..q }));
    assert(members.last() == members[members.len() - 1]);
    assert(is_row(ctx, members.last(), ip));
    assert(is_row(ctx, members[0], ip));
    assert forall|w: Text| #[trigger] variables(query).contains(w) implies !is_table(w) by {}
    lemma_e_there(ctx, asked, members, u);
    lemma_e_there(ctx, asked, members, v);
    assert(!asked.typed.dom().contains("n"@)) by {
        assert(first_of(g) == members[0]);
    }
    let all = said(query.condition@[0]);
    assert(query.condition@.len() == 1 && query.condition@[0].says == Says::Part(all)
        && stands_off(all, count.at));
    if let Kind::And(of) = all.is {
        let more = of@[2];
        assert(children(all) =~= of@);
        assert(children(all)[2] == more);
        assert(stands_off(more, count.at));
        assert(test_holds(asked, of@[0], 1)) by {
            reveal(test_holds);
        }
        assert(test_holds(asked, of@[1], 1)) by {
            reveal(test_holds);
        }
        lemma_over_three(asked, more, count.at, members.len() as int);
        assert forall|i: int| 0 <= i < of@.len() implies test_holds(
            asked,
            #[trigger] of@[i],
            1,
        ) by {
            assert(i == 0 || i == 1 || i == 2);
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

/// `$n` is what the line of `outcome` counts.
#[verifier::spinoff_prover]
proof fn lemma_held_n(
    q: Asked,
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        q.totals.dom().contains(part_in(query.outcome@[0]).at),
    ensures
        assign_all(q, query.outcome@).contains_key("n"@),
        assign_all(q, query.outcome@)["n"@] == q.totals[part_in(query.outcome@[0]).at],
{
    hide(value_in);
    let lines = query.outcome@;
    let count = part_in(lines[0]);
    let n = q.totals[count.at];
    assert(lines.drop_last() =~= Seq::empty());
    assert(lines.last() == lines[0]);
    assert(assignment(lines[0]) == Some(("n"@, count)));
    assert(assign_all(q, lines.drop_last()) == q.held);
    assert(meant_value(Asked { held: q.held, ..q }, count, 0) == n) by {
        reveal(value_in);
    }
}

/// The pages give a detection.
#[verifier::spinoff_prover]
proof fn lemma_gives_some(
    ctx: Pages,
    m: means::Module,
    asked: Matched,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_example(ctx, a, b, login, id, ip),
        window_of(ctx.query) == Some(asked),
        asked.kind is Hop,
        asked.seconds == Some(300i64),
        ctx.base.env == the_env(m),
    ensures
        gives_some(ctx),
{
    hide(the_row);
    hide(the_env);
    hide(joined_rows);
    hide(condition_met);
    hide(found_of);
    hide(totals_fit);
    let query = ctx.query;
    let u = a.of@;
    lemma_query(query, a, b, login, id, ip);
    assert(variables(query).contains(u));
    assert forall|w: Text| #[trigger] variables(query).contains(w) implies source_of(ctx, w)
        is Events by {}
    let first = Some(first_window());
    lemma_four(ctx, a, b, login, id, ip);
    lemma_joined_are(ctx, first_window(), a, b, login, id, ip);
    let before = joined_rows(ctx, keeps(ctx, Some(before_window())));
    assert(before.len() == 0) by {
        lemma_joined_are(ctx, before_window(), a, b, login, id, ip);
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
            lemma_group_met(ctx, g, totals, a, b, login, id, ip);
        }
    }
    lemma_detects(ctx, m, asked, ip, u);
}

// ---- The theorem of the run
/// A run of four events gives the rule all that the theorem asks of it, and a detection, by any
/// module and any text.
pub(super) proof fn lemma_some_joined_run(
    m: means::Module,
    source: Text,
    query: Query,
    asked: Matched,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
) -> (r: (Pages, World, Lie))
    requires
        is_joined_rule(query, a, b, login, id, ip),
        are_named(a, b, login, id),
        window_of(query) == Some(asked),
        schema_told(a, login, id),
    ensures
        r.0.query == query,
        r.0.base.query == source,
        r.1.module == m,
        r.0.data.events.len() == 4,
        gives_some(r.0),
        is_joined_run(r.0, asked, r.1, r.2, a, b, login, id, ip),
{
    hide(is_example);
    hide(joined_gives);
    hide(gives_some);
    hide(zeros_typed);
    hide(has_time);
    hide(the_env);
    hide(the_row);
    let t = compared_to(query);
    let ctx = the_pages(m, source, query, t);
    let w = the_world(m, t);
    let lie = the_lie();
    lemma_is_example(m, source, query, a, b, login, id, ip);
    lemma_gives(m, source, query, asked, a, b, login, id, ip);
    assert(ctx.data.events.len() == 4) by {
        reveal(is_example);
    }
    assert(asked.kind is Hop && asked.seconds == Some(300i64)) by {
        assert(is_rule_of_two(query, a, b, login, id, ip));
    }
    assert(ctx.base.env == the_env(m));
    lemma_gives_some(ctx, m, asked, a, b, login, id, ip);
    assert(host_is_text(a) && host_is_text(b)) by {
        assert(steps_of(b) == steps_of(a));
    }
    (ctx, w, lie)
}

} // verus!
