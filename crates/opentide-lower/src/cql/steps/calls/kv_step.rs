//! `kvParse()` with its defaults, `as=` or `prefix=`, `field=` and `override=`: a filter
//! that the profile leaves open, and a `map` that puts into each column that a later
//! stage reads the value that the text's pairs give it.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::asks::true_there;
use super::super::super::filter::RAW;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::{lemma_worth_planned, lemma_worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{lemma_behind_closed, lemma_unchanged};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{can_set, lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields::fields_of;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields_set::{each_of, lemma_sets_as, lemma_with_named, writes};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::filters::lemma_coalesce;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::kv_found::a_key;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::kv_named::{last_of, lemma_kv_field, lemma_kv_other, picked};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::kv_stage::lemma_filtered_named;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::with_all;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::named::allows_alike;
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
use super::super::super::kv_build::Pairs;
#[cfg(verus_keep_ghost)]
use super::super::super::kv_build::defaults;
#[cfg(verus_keep_ghost)]
use super::super::super::kv_value::{
    held, kv_term, lemma_kv_term, lemma_kv_term_none, lemma_kv_term_one,
};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, args_of, argument, field, open_name, unticked};
use super::super::super::names::{Names, chars_of};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{lists_read, read_behind};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::{
    each_zero_or_one, kv_args, kv_gives, kv_key, kv_means, kv_plain, kv_read, kv_value, kv_word,
    read_or_outside, under,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{name_in, names_given, spelled, switch};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::filters::{genuine, passing, row_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{assign_all, kv_name, kv_set};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, text_of, there};
use super::super::super::{Columns, Flow, Lowerer, wide};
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
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_literal_tells, lemma_open_tells, lemma_present_tells, tells, true_when, worth,
};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};

verus! {

#[cfg(verus_keep_ghost)]
/// The names that a stage answers for.
type Named = spec_fn(Text) -> bool;

/// The columns of a `map`, none of them a number.
spec fn columns_said(set: Seq<String>) -> Seq<(Text, bool)> {
    set.map_values(|one: String| (one@, false))
}

/// The texts of some strings.
spec fn texts_said(all: Seq<String>) -> Seq<Text> {
    all.map_values(|one: String| one@)
}

/// What [`kv_columns`] gives covers the fields that a later stage reads.
proof fn lemma_set_covers(
    columns: Seq<String>,
    set: Seq<String>,
    keys: Seq<String>,
    prefix: Text,
    named: Named,
    query: Text,
    later: ByteSpan,
)
    requires
        set.len() == keys.len(),
        forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k])@ == prefix + keys[k]@ && a_key(keys[k]@),
        forall|c: int, key: Text|
            #![trigger columns[c], prefix + key]
            0 <= c < columns.len() && a_key(key) && columns[c]@ == prefix + key ==> exists|k: int|
                0 <= k < set.len() && (#[trigger] set[k])@ == columns[c]@,
        lists_read(query, later, crate::cql::names::texts_of(columns)),
        named == read_or_outside(query, later, prefix),
    ensures
        covers(columns_said(set), texts_said(keys), prefix, named),
{
    let names_set = columns_said(set);
    let key_texts = texts_said(keys);
    let set_texts = crate::cql::names::texts_of(set);
    let all = crate::cql::names::texts_of(columns);
    assert forall|k: int| 0 <= k < set_texts.len() implies (#[trigger] set_texts[k]) == prefix
        + key_texts[k] && a_key(key_texts[k]) by {
        assert(set[k]@ == prefix + keys[k]@);
    }
    assert forall|c: int, key: Text|
        #![trigger all[c], prefix + key]
        0 <= c < all.len() && a_key(key) && all[c] == prefix + key implies exists|k: int|
        0 <= k < set_texts.len() && #[trigger] set_texts[k] == all[c] by {
        assert(columns[c]@ == prefix + key);
        let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k])@ == columns[c]@;
        assert(set_texts[k] == all[c]);
    }
    assert forall|name: Text| #[trigger] named(name) && under(prefix, name) implies all.contains(
        name,
    ) by {
        assert(read_behind(query, later)(name));
    }
    lemma_covers(names_set, key_texts, prefix, named, set_texts, all);
}

#[cfg(verus_keep_ghost)]
/// What each column is said to hold.
type ColumnsSay = spec_fn(int) -> Says;

/// The prefix that a query gives, from the one that names start with.
spec fn pre_of(prefix: Text) -> Text {
    if prefix.len() == 0 {
        prefix
    } else {
        prefix.drop_last()
    }
}

/// What a column is set to, from the field's value and the column's own.
spec fn column_value(e: Env, key: Text, of: Value, old: Value, over: bool) -> Value {
    let new = kv_term(e, key, formal::as_text(of));
    if over {
        or_else(new, old)
    } else {
        or_else(old, new)
    }
}

/// What the `map` leaves of an event.
spec fn set_to(from: Text, over: bool, columns: Seq<(Text, bool)>, keys: Seq<Text>) -> spec_fn(
    Ground,
    Event,
) -> Event {
    |g: Ground, x: Event|
        with_all(
            x,
            columns,
            Seq::new(
                columns.len(),
                |k: int| column_value(g.env, keys[k], x(from), x(columns[k].0), over),
            ),
        )
}

/// What the columns of the `map` are to be: each a field whose name is the prefix and a
/// key, and every other named field no such name.
spec fn covers(
    columns: Seq<(Text, bool)>,
    keys: Seq<Text>,
    prefix: Text,
    named: spec_fn(Text) -> bool,
) -> bool {
    &&& columns.len() == keys.len()
    &&& forall|k: int|
        0 <= k < columns.len() ==> {
            &&& (#[trigger] columns[k]).0 == prefix + keys[k]
            &&& a_key(keys[k])
        }
    &&& forall|name: Text, key: Text|
        #![trigger named(name), prefix + key]
        named(name) && a_key(key) && name == prefix + key ==> exists|k: int|
            0 <= k < columns.len() && (#[trigger] columns[k]).0 == name
}

/// What the term for a column's key is worth.
spec fn new_says(from: Text, key: Text) -> Says {
    |q: Asked| kv_term(q.env, key, formal::as_text(field(q, from)))
}

/// What a column is set to.
spec fn column_says(from: Text, column: Text, key: Text, over: bool) -> Says {
    |q: Asked| column_value(q.env, key, field(q, from), field(q, column), over)
}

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

proof fn lemma_column_holds(
    names: crate::told::plans::Names,
    query: Text,
    cols: crate::cql::meaning::Layout,
    from: Text,
    column: Text,
    key: Text,
    over: bool,
)
    requires
        from.len() > 0,
        column.len() > 0,
        forall|g: Ground| #[trigger] (names.given)(g) ==> flow::vendors(g),
    ensures
        holds_field(names, query, cols, column_says(from, column, key, over), false),
{
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = column_says(from, column, key, over)(asked(ground(w), query, cols, row));
        settled(v) && one_string(v)
    } by {
        let q = asked(ground(w), query, cols, row);
        assert(q.env == w.env);
        assert((names.given)(ground(w)));
        assert(flow::vendors(ground(w)));
        let new = kv_term(q.env, key, formal::as_text(field(q, from)));
        assert(crate::cql::seen::vendors(q.env));
        lemma_kv_term_one(q.env, key, formal::as_text(field(q, from)));
        assert(settled(new)) by {
            reveal_with_fuel(opentide_semantics::value::one, 1);
        }
        lemma_field_settled(ground(w), query, cols, row, column);
    }
}

proof fn lemma_read_keys(s: Text, separator: char)
    ensures
        kv_read(s, separator) matches Some(ps) ==> forall|i: int|
            0 <= i < ps.len() ==> a_key((#[trigger] ps[i]).0),
    decreases s.len(),
{
    if s.len() > 0 {
        if s[0] == ' ' {
            lemma_read_keys(s.skip(1), separator);
        } else {
            let w = crate::cql::stages::parsed::run(s, |c: char| kv_word(c, separator));
            if w < s.len() && s[w as int] == separator {
                if w > 0 {
                    let rest = s.skip((w + 1) as int);
                    if let Some((value, used)) = kv_value(rest, separator) {
                        if used <= rest.len() {
                            lemma_read_keys(rest.skip(used as int), separator);
                            if let Some(ps) = kv_read(s, separator) {
                                let more = kv_read(rest.skip(used as int), separator)->0;
                                let key = s.take(w as int);
                                assert(ps == seq![(key, value)] + more);
                                assert forall|i: int| 0 <= i < ps.len() implies a_key(
                                    (#[trigger] ps[i]).0,
                                ) by {
                                    if i == 0 {
                                        assert forall|j: int| 0 <= j < key.len() implies kv_key(
                                            #[trigger] key[j],
                                        ) by {}
                                    } else {
                                        assert(ps[i] == more[i - 1]);
                                    }
                                }
                            }
                        }
                    }
                }
            } else if w > 0 && w <= s.len() {
                lemma_read_keys(s.skip(w as int), separator);
            }
        }
    }
}

proof fn lemma_read_nothing()
    ensures
        kv_read(Seq::<char>::empty(), '=') == Some(Seq::<(Text, Text)>::empty()),
{
}

proof fn lemma_all_kept(pairs: Seq<(Text, Text)>, keep: spec_fn((Text, Text)) -> bool)
    requires
        forall|p: (Text, Text)| #[trigger] keep(p),
    ensures
        pairs.filter(keep) == pairs,
    decreases pairs.len(),
{
    reveal(Seq::filter);
    if pairs.len() > 0 {
        lemma_all_kept(pairs.drop_last(), keep);
        assert(pairs.drop_last().push(pairs.last()) =~= pairs);
    }
}

/// With no value left out, the last pair of a key is the one that counts.
proof fn lemma_picked_last(pairs: Seq<(Text, Text)>, key: Text, exclude: bool)
    requires
        !exclude,
    ensures
        picked(pairs, key, false, exclude) == last_of(pairs, key),
{
    let keep = |p: (Text, Text)| !(exclude && p.1.len() == 0);
    assert forall|p: (Text, Text)| #[trigger] keep(p) by {}
    lemma_all_kept(pairs, keep);
}

/// The `map` has in every named field what the pairs give, where the text is read.
#[verifier::spinoff_prover]
proof fn lemma_set_as(
    g: Ground,
    x: Event,
    from: Text,
    over: bool,
    columns: Seq<(Text, bool)>,
    keys: Seq<Text>,
    prefix: Text,
    named: spec_fn(Text) -> bool,
    name: Text,
)
    requires
        from.len() > 0,
        prefix.len() == 0 || (prefix.len() >= 2 && prefix.last() == '.'),
        covers(columns, keys, prefix, named),
        kv_plain(text_of(x(from))),
        kv_read(text_of(x(from)), '=') is Some,
        name.len() > 0,
        named(name),
    ensures
        set_to(from, over, columns, keys)(g, x)(name) == kv_set(
            x,
            kv_read(text_of(x(from)), '=')->0,
            pre_of(prefix),
            over,
            false,
            false,
        )(name),
{
    hide(kv_set);
    hide(kv_read);
    hide(kv_plain);
    let pairs = kv_read(text_of(x(from)), '=')->0;
    let pre = pre_of(prefix);
    let values = Seq::new(
        columns.len(),
        |k: int| column_value(g.env, keys[k], x(from), x(columns[k].0), over),
    );
    assert forall|key: Text| #[trigger] kv_name(pre, key) == prefix + key by {
        if prefix.len() > 0 {
            assert(pre + seq!['.'] =~= prefix);
        } else {
            assert(prefix + key =~= key);
        }
    }
    lemma_with_named(x, columns, values, name);
    let i = crate::cql::flow::maps::last_of(
        crate::cql::flow::layouts::columns_of(columns),
        crate::cql::meaning::column_of(name),
    );
    if i >= 0 {
        let key = keys[i];
        assert(columns[i].0 == prefix + key);
        assert(kv_name(pre, key) == name);
        assert(set_to(from, over, columns, keys)(g, x)(name) == column_value(
            g.env,
            key,
            x(from),
            x(name),
            over,
        ));
        lemma_set_field(g.env, x, from, over, pre, key, name);
    } else {
        assert(set_to(from, over, columns, keys)(g, x)(name) == x(name));
        lemma_read_keys(text_of(x(from)), '=');
        assert forall|j: int| 0 <= j < pairs.len() implies name != kv_name(
            pre,
            (#[trigger] pairs[j]).0,
        ) by {
            let key = pairs[j].0;
            assert(a_key(key));
            assert(kv_name(pre, key) == prefix + key);
            if name == prefix + key {
                let k = choose|k: int| 0 <= k < columns.len() && (#[trigger] columns[k]).0 == name;
                assert(columns[k].0 != name);
            }
        }
        lemma_kv_other(x, pairs, pre, over, false, false, name);
    }
}

/// A column of a key has what the pairs give it.
#[verifier::spinoff_prover]
proof fn lemma_set_field(e: Env, x: Event, from: Text, over: bool, pre: Text, key: Text, name: Text)
    requires
        a_key(key),
        kv_name(pre, key) == name,
        kv_plain(text_of(x(from))),
        kv_read(text_of(x(from)), '=') is Some,
    ensures
        column_value(e, key, x(from), x(name), over) == kv_set(
            x,
            kv_read(text_of(x(from)), '=')->0,
            pre,
            over,
            false,
            false,
        )(name),
{
    hide(kv_set);
    hide(kv_read);
    hide(kv_plain);
    let pairs = kv_read(text_of(x(from)), '=')->0;
    lemma_kv_field(x, pairs, pre, over, false, false, key);
    lemma_picked_last(pairs, key, false);
    let of = x(from);
    match formal::as_text(of) {
        Some(t) => {
            assert(text_of(of) == t);
            lemma_kv_term(e, key, t, pairs);
        },
        None => {
            assert(text_of(of) =~= Seq::<char>::empty());
            lemma_read_nothing();
            assert(pairs =~= Seq::<(Text, Text)>::empty());
            lemma_kv_term_none(e, key);
        },
    }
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

/// The filter and the `map` are `kvParse()`.
proof fn lemma_kv_step(
    j: formal::Json,
    names: crate::told::plans::Names,
    s: Shape,
    may: flow::May,
    query: Text,
    cols: crate::cql::meaning::Layout,
    says: spec_fn(Asked) -> bool,
    from: Text,
    over: bool,
    columns: Seq<(Text, bool)>,
    keys: Seq<Text>,
    prefix: Text,
    named: spec_fn(Text) -> bool,
)
    requires
        from.len() > 0,
        prefix.len() == 0 || (prefix.len() >= 2 && prefix.last() == '.'),
        covers(columns, keys, prefix, named),
        forall|q: Asked|
            #![trigger says(q)]
            says(q) == (second(q.env, open_name("kv_zero"@)) ==> formal::as_text(
                field(q, from),
            ) is Some),
        flow::flows(
            j,
            names,
            s,
            flow::behind(
                flow::behind(may, passing(query, cols, says)),
                flow::each_by(made_by(set_to(from, over, columns, keys))),
            ),
        ),
    ensures
        flow::flows(
            j,
            names,
            s,
            flow::behind(
                may,
                crate::cql::stages::named::on_named(
                    each_zero_or_one(
                        kv_gives(pre_of(prefix), from, over, false, false, '=', false),
                    ),
                    named,
                ),
            ),
        ),
{
    let to = set_to(from, over, columns, keys);
    let gives = kv_gives(pre_of(prefix), from, over, false, false, '=', false);
    assert forall|g: Ground, x: Event|
        #![trigger genuine(g, query, cols, x)]
        genuine(g, query, cols, x) implies if says(asked(g, query, cols, row_of(x))) {
        allows_alike(gives, to, named, g, x)
    } else {
        gives(g, x, None)
    } by {
        let q = asked(g, query, cols, row_of(x));
        assert(x(from) == field(q, from));
        let v = x(from);
        let t = text_of(v);
        assert(kv_read(Seq::<char>::empty(), '=') == Some(Seq::<(Text, Text)>::empty()));
        if formal::as_text(v) is None {
            assert(t =~= Seq::<char>::empty());
            assert(kv_plain(t));
        }
        if says(q) {
            let read = kv_plain(t) && kv_read(t, '=') is Some;
            let y = if !there(v) {
                x
            } else if read {
                let pairs = kv_read(t, '=')->0;
                if pairs.len() == 0 {
                    x
                } else {
                    kv_set(x, pairs, pre_of(prefix), over, false, false)
                }
            } else {
                to(g, x)
            };
            assert(gives(g, x, Some(y)));
            assert forall|name: Text| name.len() > 0 && #[trigger] named(name) implies y(name)
                == to(g, x)(name) by {
                if !there(v) {
                    assert(t =~= Seq::<char>::empty());
                    assert(kv_plain(t));
                }
                if kv_plain(t) && kv_read(t, '=') is Some {
                    lemma_set_as(g, x, from, over, columns, keys, prefix, named, name);
                    let pairs = kv_read(t, '=')->0;
                    if pairs.len() == 0 {
                        lemma_kv_other(x, pairs, pre_of(prefix), over, false, false, name);
                    }
                }
            }
        } else {
            assert(formal::as_text(v) is None);
        }
    }
    assert forall|g: Ground, a: Event, b: Event|
        #![trigger to(g, a), to(g, b)]
        alike(a, b) implies alike(to(g, a), to(g, b)) by {
        assert(a(from) == b(from));
        assert forall|k: int| 0 <= k < columns.len() implies #[trigger] a(columns[k].0) == b(
            columns[k].0,
        ) by {
            assert(columns[k].0 == prefix + keys[k]);
            assert(a_key(keys[k]));
        }
        assert(Seq::new(
            columns.len(),
            |k: int| column_value(g.env, keys[k], a(from), a(columns[k].0), over),
        ) =~= Seq::new(
            columns.len(),
            |k: int| column_value(g.env, keys[k], b(from), b(columns[k].0), over),
        ));
        assert forall|n: Text| n.len() > 0 implies #[trigger] to(g, a)(n) == #[trigger] to(g, b)(
            n,
        ) by {
            assert(a(n) == b(n));
        }
    }
    lemma_filtered_named(j, names, s, may, query, cols, says, to, gives, named);
}

/// A `map` of the columns, each said as [`column_says`] has it, sets them so.
proof fn lemma_writes(
    names: crate::told::plans::Names,
    s: Shape,
    from: Text,
    over: bool,
    columns: Seq<(Text, bool)>,
    keys: Seq<Text>,
    says: ColumnsSay,
)
    requires
        from.len() > 0,
        columns.len() == keys.len(),
        forall|k: int| 0 <= k < columns.len() ==> (#[trigger] columns[k]).0.len() > 0,
        forall|k: int|
            0 <= k < columns.len() ==> #[trigger] says(k) == column_says(
                from,
                columns[k].0,
                keys[k],
                over,
            ),
    ensures
        flow::puts::sets_as(
            names,
            s,
            columns,
            each_of(says, columns.len()),
            made_by(set_to(from, over, columns, keys)),
        ),
{
    let to = set_to(from, over, columns, keys);
    assert(writes(names, s, columns, says, to)) by {
        assert forall|w: World, row: Record|
            #![trigger has_plans(w, names), fit(ground(w), s, row)]
            has_plans(w, names) && fit(ground(w), s, row) implies {
            let had = event_of(ground(w), s.query, s.cols, row);
            alike(
                to(ground(w), had),
                with_all(
                    had,
                    columns,
                    each_of(says, columns.len())(asked(ground(w), s.query, s.cols, row)),
                ),
            )
        } by {
            let q = asked(ground(w), s.query, s.cols, row);
            let had = event_of(ground(w), s.query, s.cols, row);
            assert(had(from) == field(q, from));
            assert(q.env == ground(w).env);
            let a = Seq::new(
                columns.len(),
                |k: int| column_value(ground(w).env, keys[k], had(from), had(columns[k].0), over),
            );
            let b = each_of(says, columns.len())(q);
            assert forall|k: int| 0 <= k < columns.len() implies a[k] == b[k] by {
                assert(columns[k].0.len() > 0);
                assert(had(columns[k].0) == field(q, columns[k].0));
                assert(says(k) == column_says(from, columns[k].0, keys[k], over));
            }
            assert(a =~= b);
        }
    }
    lemma_sets_as(names, s, columns, says, to);
}

/// The columns that [`kv_columns`] gives cover the named fields that it lists.
proof fn lemma_covers(
    columns: Seq<(Text, bool)>,
    keys: Seq<Text>,
    prefix: Text,
    named: spec_fn(Text) -> bool,
    set: Seq<Text>,
    all: Seq<Text>,
)
    requires
        columns.len() == keys.len(),
        columns.len() == set.len(),
        forall|k: int| 0 <= k < set.len() ==> (#[trigger] columns[k]).0 == set[k],
        forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k]) == prefix + keys[k] && a_key(keys[k]),
        forall|c: int, key: Text|
            #![trigger all[c], prefix + key]
            0 <= c < all.len() && a_key(key) && all[c] == prefix + key ==> exists|k: int|
                0 <= k < set.len() && #[trigger] set[k] == all[c],
        forall|name: Text| #[trigger] named(name) && under(prefix, name) ==> all.contains(name),
    ensures
        covers(columns, keys, prefix, named),
{
    assert forall|k: int| 0 <= k < columns.len() implies {
        &&& (#[trigger] columns[k]).0 == prefix + keys[k]
        &&& a_key(keys[k])
    } by {
        assert(set[k] == prefix + keys[k]);
    }
    assert forall|name: Text, key: Text|
        #![trigger named(name), prefix + key]
        named(name) && a_key(key) && name == prefix + key implies exists|k: int|
        0 <= k < columns.len() && (#[trigger] columns[k]).0 == name by {
        assert(name.take(prefix.len() as int) =~= prefix);
        assert(all.contains(name));
        let c = choose|c: int| 0 <= c < all.len() && all[c] == name;
        assert(all[c] == prefix + key);
        let k = choose|k: int| 0 <= k < set.len() && #[trigger] set[k] == all[c];
        assert(columns[k].0 == name);
    }
}

/// What `kvParse()` is asked with, where this proves it: the field, what stands before a
/// key in a column's name, and `override`.
spec fn asked_with(call: Call, from: Text, prefix: Text, over: bool) -> bool {
    &&& kv_args(call) == Some((pre_of(prefix), from, over, false, false, '=', false))
    &&& from.len() > 0
    &&& prefix.len() == 0 || (prefix.len() >= 2 && prefix.last() == '.' && prefix[0] != '@'
        && prefix[0] != '#')
}

/// An argument whose name is none of those a call may have is not among them.
proof fn lemma_not_given(args: Seq<(Text, opentide_cql::reading::Arg)>, name: Text)
    requires
        forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).0 != name,
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        assert(args[0].0 != name);
        assert forall|i: int| 0 <= i < args.skip(1).len() implies (#[trigger] args.skip(1)[i]).0
            != name by {
            assert(args.skip(1)[i] == args[i + 1]);
        }
        lemma_not_given(args.skip(1), name);
    }
}

} // verus!

/// The field that `kvParse()` reads, where it is one.
#[verus_spec(r =>
    ensures
        r matches Some(from) ==> from@.len() > 0 && (match names_given(args_of(*call), "field"@) {
            Some(named) => if argument(args_of(*call), "field"@) is None {
                from@ == "@rawstring"@
            } else {
                named.len() == 1 && from@ == named[0]
            },
            None => false,
        }),
)]
fn kv_from(call: &Call) -> Option<String> {
    let names = names_written(call, "field")?;
    proof! {
        lemma_argument(call.args@, "field"@);
        reveal_strlit("@rawstring");
    }
    if call.get("field").is_none() {
        return Some(RAW.to_owned());
    }
    // An array is not a field here, as for the rest of `kvParse()`.
    call.literal("field")?;
    if names.len() != 1 || names[0].as_str().unicode_len() == 0 {
        return None;
    }
    Some(names[0].clone())
}

/// What stands before a key in a column's name, from `as=` or `prefix=`.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> {
            &&& p@.len() == 0 || (p@.len() >= 2 && p@.last() == '.' && p@[0] != '@' && p@[0] != '#')
            &&& match (argument(args_of(*call), "as"@), argument(args_of(*call), "prefix"@)) {
                (None, None) => p@.len() == 0,
                (Some(arg), None) => name_in(arg) == Some(pre_of(p@)),
                (None, Some(arg)) => spelled(arg) == Some(pre_of(p@)),
                _ => false,
            }
        },
)]
fn kv_prefix(call: &Call) -> Option<String> {
    proof! {
        lemma_argument(call.args@, "as"@);
        lemma_argument(call.args@, "prefix"@);
    }
    let given = match (call.get("as"), call.get("prefix")) {
        (None, None) => return Some(String::new()),
        (Some(given), None) | (None, Some(given)) => given,
        _ => return None,
    };
    let text = given.literal()?;
    let chars = chars_of(text.as_str());
    if chars.is_empty() {
        return None;
    }
    let first = chars[0];
    // Backticks quote a name, and every event keeps its `@` and `#` fields.
    if first == '`' || first == '@' || first == '#' || chars[chars.len() - 1] == '.' {
        return None;
    }
    let mut prefix = text.clone();
    prefix.push('.');
    proof! {
        assert(prefix@.drop_last() =~= text@);
        assert(unticked(text@) == text@);
    }
    Some(prefix)
}

/// The field, the prefix and `override` of a `kvParse()` whose other arguments are
/// left out.
#[verus_spec(r =>
    ensures
        r matches Some((from, prefix, over)) ==> asked_with(*call, from@, prefix@, over),
)]
fn kv_asked(call: &Call) -> Option<(String, String, bool)> {
    let only = [
        "field",
        "as",
        "prefix",
        "override",
        "onDuplicate",
        "excludeEmpty",
        "separatorPadding",
    ];
    if !call.only(&only) {
        return None;
    }
    // Written out, a default asks for what is done without it.
    proof! {
        reveal_strlit("keepLast");
        reveal_strlit("unknown");
        reveal_strlit("onDuplicate");
        reveal_strlit("excludeEmpty");
        reveal_strlit("separatorPadding");
    }
    written_as(call, "onDuplicate", "keepLast")?;
    written_as(call, "separatorPadding", "unknown")?;
    let empty = switched(call, "excludeEmpty", false)?;
    // The code behind reads the flag so.
    match call.flag("excludeEmpty", false) {
        Some(false) if !empty => {}
        _ => return None,
    }
    let from = kv_from(call)?;
    let prefix = kv_prefix(call)?;
    let over = call.flag("override", false)?;
    proof! {
        let args = args_of(*call);
        reveal_strlit("field");
        reveal_strlit("as");
        reveal_strlit("prefix");
        reveal_strlit("override");
        reveal_strlit("onDuplicate");
        reveal_strlit("excludeEmpty");
        reveal_strlit("separator");
        reveal_strlit("separatorPadding");
        reveal_strlit("@rawstring");
        lemma_argument(call.args@, "override"@);
        assert(switch(args, "override"@, false) == Some(over));
        let all = seq![
            "as"@,
            "excludeEmpty"@,
            "field"@,
            "onDuplicate"@,
            "override"@,
            "prefix"@,
            "separator"@,
            "separatorPadding"@,
        ];
        assert forall|i: int| 0 <= i < args.len() implies {
            let n = (#[trigger] args[i]).0;
            n == "field"@ || n == "as"@ || n == "prefix"@ || n == "override"@
                || n == "onDuplicate"@ || n == "excludeEmpty"@ || n == "separatorPadding"@
        } by {
            assert(args[i].0 == call.args@[i].0@);
            let k = choose|k: int| 0 <= k < only@.len() && (#[trigger] only@[k])@ == call.args@[i].0@;
        }
        assert forall|i: int| 0 <= i < args.len() implies all.contains((#[trigger] args[i]).0) by {
            assert(all[0] == "as"@ && all[1] == "excludeEmpty"@ && all[2] == "field"@ && all[3] == "onDuplicate"@);
            assert(all[4] == "override"@ && all[5] == "prefix"@ && all[7] == "separatorPadding"@);
        }
        assert forall|i: int, j: int|
            #![trigger args[i], args[j]]
            0 <= i < args.len() && 0 <= j < args.len() && args[i].0 == args[j].0 implies i == j by {
            assert(args[i].0 == call.args@[i].0@);
            assert(args[j].0 == call.args@[j].0@);
        }
        lemma_not_given(args, "separator"@);
        assert(kv_word('=', ' '));
        assert(switch(args, "excludeEmpty"@, false) == Some(false));
        assert(crate::cql::stages::parsed::one_char(args, "separator"@, '=') == Some('='));
        assert(names_given(args, "field"@) is Some);
        assert(switch(args, "override"@, false) == Some(over));
        assert(call.stray == false);
        assert(crate::cql::stages::read::columns::of_parameters(args, all));
        assert(crate::cql::stages::read::columns::once_each(args));
        assert(from@.len() > 0);
        assert(prefix@.len() == 0 || (prefix@.len() >= 2 && prefix@.last() == '.' && prefix@[0] != '@' && prefix@[0] != '#'));
        assert(kv_args(*call) is Some);
        assert(kv_args(*call)->Some_0.0 =~= pre_of(prefix@));
        assert(kv_args(*call)->Some_0.1 =~= from@);
    }
    Some((from, prefix, over))
}

/// A parameter that is left out, or written as this word.
#[verus_spec(r =>
    ensures
        r is Some ==> match argument(args_of(*call), parameter@) {
            Some(arg) => spelled(arg) == Some(word@),
            None => true,
        },
)]
fn written_as(call: &Call, parameter: &str, word: &str) -> Option<()> {
    let Some(arg) = given(call, parameter) else {
        return Some(());
    };
    let written = text_written(arg)?.as_str();
    // The code behind reads the literal.
    let read = call.literal(parameter)?;
    if written != word || read.as_str() != word {
        return None;
    }
    Some(())
}

/// The key of a column: what follows the prefix in its name, where that is one.
/// `Err` where something follows it that no key of the proved forms is.
#[verus_spec(r =>
    ensures
        r matches Ok(Some(key)) ==> column@ == prefix@ + key@ && a_key(key@),
        r matches Ok(None) ==> forall|key: Text| a_key(key) ==> column@ != #[trigger] (prefix@ + key),
)]
fn key_of(column: &str, prefix: &str) -> Result<Option<String>, ()> {
    let name = chars_of(column);
    let head = chars_of(prefix);
    let mut at = 0;
    let mut starts = head.len() <= name.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= head@.len(),
            name@ == column@,
            head@ == prefix@,
            starts ==> head@.len() <= name@.len() && name@.take(at as int) == head@.take(at as int),
            !starts ==> name@.len() < head@.len() || name@.take(head@.len() as int) != head@,
        decreases head@.len() - at + (if starts { 1int } else { 0int }),
    ))]
    while starts && at < head.len() {
        if name[at] == head[at] {
            proof! {
                assert(name@.take(at + 1) =~= name@.take(at as int).push(name@[at as int]));
                assert(head@.take(at + 1) =~= head@.take(at as int).push(head@[at as int]));
            }
            at += 1;
        } else {
            starts = false;
            proof! { assert(name@.take(head@.len() as int)[at as int] != head@[at as int]); }
        }
    }
    if !starts {
        proof! {
            assert forall|key: Text| a_key(key) implies column@ != #[trigger] (prefix@ + key) by {
                if column@ == prefix@ + key {
                    assert(name@.take(head@.len() as int) =~= head@);
                }
            }
        }
        return Ok(None);
    }
    proof! { assert(head@.take(at as int) =~= head@); }
    let mut key = String::new();
    let mut i = head.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            head@.len() <= i <= name@.len(),
            name@ == column@,
            head@ == prefix@,
            key@ == name@.subrange(head@.len() as int, i as int),
            forall|k: int| 0 <= k < key@.len() ==> kv_key(#[trigger] key@[k]),
        decreases name@.len() - i,
    ))]
    while i < name.len() {
        let c = name[i];
        if !(c.is_ascii_alphanumeric() || c == '_' || c == '.') {
            return Err(());
        }
        key.push(c);
        proof! {
            assert(name@.subrange(head@.len() as int, i + 1) =~= name@.subrange(
                head@.len() as int,
                i as int,
            ).push(c));
        }
        i += 1;
    }
    if key.as_str().unicode_len() == 0 {
        return Err(());
    }
    proof! { assert(column@ =~= prefix@ + key@); }
    Ok(Some(key))
}

/// The columns that the `map` sets, each with its key; `None` where this does not prove
/// the stage.
#[verus_spec(r =>
    requires
        prefix@.len() == 0 || (prefix@.len() >= 2 && prefix@[0] != '@' && prefix@[0] != '#'),
    ensures
        r matches Some((set, keys)) ==> {
            &&& set@.len() == keys@.len()
            &&& forall|k: int|
                0 <= k < set@.len() ==> {
                    &&& (#[trigger] set@[k])@ == prefix@ + keys@[k]@
                    &&& a_key(keys@[k]@)
                    &&& can_set(cols.layout(), set@[k]@)
                }
            &&& forall|c: int, key: Text|
                #![trigger columns@[c], prefix@ + key]
                0 <= c < columns@.len() && a_key(key) && columns@[c]@ == prefix@ + key ==> exists|
                    k: int,
                | 0 <= k < set@.len() && (#[trigger] set@[k])@ == columns@[c]@
        },
)]
fn kv_columns(
    columns: &[String],
    prefix: &str,
    over: bool,
    cols: &Columns,
) -> Option<(Vec<String>, Vec<String>)> {
    let mut set: Vec<String> = Vec::new();
    let mut keys: Vec<String> = Vec::new();
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= columns@.len(),
            set@.len() == keys@.len(),
            prefix@.len() == 0 || (prefix@.len() >= 2 && prefix@[0] != '@' && prefix@[0] != '#'),
            forall|k: int|
                0 <= k < set@.len() ==> {
                    &&& (#[trigger] set@[k])@ == prefix@ + keys@[k]@
                    &&& a_key(keys@[k]@)
                    &&& can_set(cols.layout(), set@[k]@)
                },
            forall|c: int, key: Text|
                #![trigger columns@[c], prefix@ + key]
                0 <= c < next && a_key(key) && columns@[c]@ == prefix@ + key ==> exists|k: int|
                    0 <= k < set@.len() && (#[trigger] set@[k])@ == columns@[c]@,
        decreases columns@.len() - next,
    ))]
    while next < columns.len() {
        let column = &columns[next];
        let chars = chars_of(column.as_str());
        // Every event has its `@` and `#` fields, which keep their values.
        if !chars.is_empty() && (chars[0] == '@' || chars[0] == '#') {
            if over {
                return None;
            }
            proof! {
                assert forall|key: Text| a_key(key) implies column@ != #[trigger] (prefix@ + key) by {
                    if column@ == prefix@ + key {
                        if prefix@.len() == 0 {
                            assert((prefix@ + key)[0] == key[0]);
                            assert(kv_key(key[0]));
                        } else {
                            assert((prefix@ + key)[0] == prefix@[0]);
                        }
                    }
                }
            }
        } else {
            match key_of(column.as_str(), prefix) {
                Ok(Some(key)) => {
                    if !settable(cols, column.as_str()) {
                        return None;
                    }
                    proof_decl! { let ghost (was, had) = (set@, keys@); }
                    set.push(column.clone());
                    keys.push(key);
                    proof! {
                        assert forall|c: int, key: Text|
                            #![trigger columns@[c], prefix@ + key]
                            0 <= c < next + 1 && a_key(key) && columns@[c]@ == prefix@
                                + key implies exists|k: int|
                            0 <= k < set@.len() && (#[trigger] set@[k])@ == columns@[c]@ by {
                            if c < next {
                                let k = choose|k: int|
                                    0 <= k < was.len() && (#[trigger] was[k])@ == columns@[c]@;
                                assert(set@[k] == was[k]);
                            } else {
                                assert(set@[was.len() as int]@ == columns@[c]@);
                            }
                        }
                    }
                }
                Ok(None) => {}
                Err(()) => return None,
            }
        }
        next += 1;
    }
    Some((set, keys))
}

#[verus_verify]
impl Lowerer<'_> {
    /// The term of each column: its own value and the value of its key, whichever
    /// `override` puts first.
    #[expect(
        clippy::too_many_arguments,
        reason = "what the proof of one column speaks of"
    )]
    #[verus_spec(r =>
        requires
            flow.told(self.query@, self.plans()),
            from@.len() > 0,
            defaults(*pairs),
            text_is(self.plans(), self.query@, flow.cols.layout(), *text, from@),
            set@.len() == keys@.len(),
            forall|k: int| 0 <= k < set@.len() ==> (#[trigger] set@[k])@.len() > 0 && a_key(keys@[k]@),
        ensures
            r@.len() == set@.len(),
            forall|k: int|
                0 <= k < set@.len() ==> {
                    &&& (#[trigger] r@[k]).name@ == set@[k]@
                    &&& !r@[k].number
                    &&& worth_there(self.plans(), self.query@, flow.cols.layout(), r@[k].value, column_says(from@, set@[k]@, keys@[k]@, over))
                    &&& holds_field(self.plans(), self.query@, flow.cols.layout(), column_says(from@, set@[k]@, keys@[k]@, over), false)
                },
    )]
    fn kv_fields(
        &self,
        flow: &Flow,
        from: &str,
        text: &Term,
        set: &[String],
        keys: &[String],
        over: bool,
        pairs: &Pairs,
        at: ByteSpan,
    ) -> Vec<Field> {
        let mut fields: Vec<Field> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= set@.len(),
                fields@.len() == next,
                set@.len() == keys@.len(),
                from@.len() > 0,
                defaults(*pairs),
                text_is(self.plans(), self.query@, flow.cols.layout(), *text, from@),
                forall|k: int| 0 <= k < set@.len() ==> (#[trigger] set@[k])@.len() > 0 && a_key(keys@[k]@),
                forall|k: int|
                    0 <= k < next ==> {
                        &&& (#[trigger] fields@[k]).name@ == set@[k]@
                        &&& !fields@[k].number
                        &&& worth_there(self.plans(), self.query@, flow.cols.layout(), fields@[k].value, column_says(from@, set@[k]@, keys@[k]@, over))
                        &&& holds_field(self.plans(), self.query@, flow.cols.layout(), column_says(from@, set@[k]@, keys@[k]@, over), false)
                    },
            decreases set@.len() - next,
        ))]
        while next < set.len() {
            proof! { assert(set@[next as int]@.len() > 0); }
            let column = &set[next];
            let value = self.kv_column(
                flow,
                from,
                text,
                column.as_str(),
                keys[next].as_str(),
                over,
                pairs,
                at,
            );
            fields.push(Field {
                name: column.clone(),
                value,
                number: false,
            });
            next += 1;
        }
        fields
    }

    /// The term of one column.
    #[expect(
        clippy::too_many_arguments,
        reason = "what the proof of one column speaks of"
    )]
    #[verus_spec(r =>
        requires
            from@.len() > 0,
            column@.len() > 0,
            a_key(key@),
            defaults(*pairs),
            text_is(self.plans(), self.query@, flow.cols.layout(), *text, from@),
        ensures
            worth_there(self.plans(), self.query@, flow.cols.layout(), r, column_says(from@, column@, key@, over)),
            holds_field(self.plans(), self.query@, flow.cols.layout(), column_says(from@, column@, key@, over), false),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only its proof reads `from`")
    )]
    fn kv_column(
        &self,
        flow: &Flow,
        from: &str,
        text: &Term,
        column: &str,
        key: &str,
        over: bool,
        pairs: &Pairs,
        at: ByteSpan,
    ) -> Term {
        proof! { lemma_plans_vendors(*self); }
        let value = self.kv_value(text, key, false, false, pairs, at);
        // A field of the event keeps its value unless told.
        let old = self.read(column, &flow.cols, at).0;
        proof_decl! {
            let ghost (names, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost new_says = new_says(from@, key@);
            let ghost old_says: Says = |q: Asked| field(q, column@);
            let ghost (made, had) = (value, old);
        }
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger]
                (crate::cql::seen::Place { query, cols }).sees(q, w, s) && has_plans(w, names) implies worth(w, made, s, new_says(q)) by {
                assert(text_worth(w, s, *text, formal::as_text(field(q, from@))));
                assert(worth(w, *text, s, held(formal::as_text(field(q, from@)))));
                assert(q.env == w.env);
            }
            lemma_worth_planned(names, query, cols, made, new_says);
            assert forall|q: Asked, w: World, s: Scope| #[trigger]
                (crate::cql::seen::Place { query, cols }).sees(q, w, s) implies worth(w, had, s, old_says(q)) by {}
            lemma_worth_there(names, query, cols, had, old_says);
        }
        let both = if over {
            vec![value, old]
        } else {
            vec![old, value]
        };
        proof_decl! { let ghost given = both@; }
        let either = Term::call("coalesce", both);
        proof_decl! { let ghost called = either; }
        proof_decl! { let ghost is = column_says(from@, column@, key@, over); }
        proof! {
            if over {
                assert(given =~= seq![made, had]);
                lemma_coalesce(names, query, cols, either, made, had, new_says, old_says);
                assert(is =~= (|q: Asked| or_else(new_says(q), old_says(q))));
            } else {
                assert(given =~= seq![had, made]);
                lemma_coalesce(names, query, cols, either, had, made, old_says, new_says);
                assert(is =~= (|q: Asked| or_else(old_says(q), new_says(q))));
            }
            lemma_column_holds(names, query, cols, from@, column@, key@, over);
        }
        let r = term(&self.s, either, at);
        proof! { lemma_as_worth(names, query, cols, r, called, is); }
        r
    }

    /// `kvParse()` with its defaults, left out or written out, and `as=` or `prefix=`,
    /// `field=` and `override=`.
    /// Where the call is another, or the columns are not ones that this proves, the
    /// flow is as it was.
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
                    #[trigger] kv_means(old(self).query@, *call, s) && final(flow).may() == flow::behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn kv_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((from, prefix, over)) = kv_asked(call) else {
            return false;
        };
        let Some((stage, columns)) = self.later_columns(call, at) else {
            return false;
        };
        let Some((set, keys)) = kv_columns(columns.as_slice(), prefix.as_str(), over, &flow.cols)
        else {
            return false;
        };
        proof_decl! {
            let ghost query = self.query@;
            let ghost later = call.at;
            let ghost named = read_or_outside(query, later, prefix@);
        }
        proof! {
            lemma_set_covers(columns@, set@, keys@, prefix@, named, query, later);
        }
        if set.is_empty() {
            proof! {
                assert(columns_said(set@) =~= Seq::empty());
                assert(texts_said(keys@) =~= Seq::empty());
            }
            proof_with! { Ghost(over), Ghost(named), Ghost(prefix@) }
            self.kv_nothing(flow, from.as_str(), stage, at);
        } else {
            proof_with! { Ghost(named), Ghost(prefix@) }
            self.kv_lower(flow, from.as_str(), &set, &keys, over, stage, at);
        }
        proof! {
            let meant = crate::cql::stages::named::on_named(
                each_zero_or_one(kv_gives(pre_of(prefix@), from@, over, false, false, '=', false)),
                named,
            );
            assert(kv_name(pre_of(prefix@), Seq::empty()) =~= prefix@);
            assert(kv_means(query, *call, meant));
        }
        true
    }

    /// The filter and the `map` of [`Lowerer::kv_step`].
    #[expect(clippy::too_many_arguments, reason = "what the stage is made of")]
    #[verus_spec(
        with
            Ghost(named): Ghost<Named>,
            Ghost(prefix): Ghost<Text>,
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            from@.len() > 0,
            prefix.len() == 0 || (prefix.len() >= 2 && prefix.last() == '.'),
            set@.len() == keys@.len(),
            forall|k: int|
                0 <= k < set@.len() ==> {
                    &&& (#[trigger] set@[k])@.len() > 0
                    &&& a_key(keys@[k]@)
                    &&& can_set(old(flow).cols.layout(), set@[k]@)
                },
            covers(columns_said(set@), texts_said(keys@), prefix, named),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == flow::behind(
                old(flow).may(),
                crate::cql::stages::named::on_named(
                    each_zero_or_one(kv_gives(pre_of(prefix), from@, over, false, false, '=', false)),
                    named,
                ),
            ),
    )]
    fn kv_lower(
        &self,
        flow: &mut Flow,
        from: &str,
        set: &Vec<String>,
        keys: &Vec<String>,
        over: bool,
        stage: usize,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost cols = was.cols.layout();
            let ghost names_set = columns_said(set@);
            let ghost key_texts = texts_said(keys@);
            let ghost says: spec_fn(Asked) -> bool = |q: Asked|
                second(q.env, open_name("kv_zero"@)) ==> formal::as_text(field(q, from@)) is Some;
        }
        let text = self.kv_text(from, &flow.cols, at);
        self.kv_filter(flow, from, &text, at);
        self.kv_put(flow, from, &text, set, keys, over, at);
        wide::open(&mut flow.cols.open, stage, Names::new());
        proof! {
            let stage_of = kv_gives(pre_of(prefix), from@, over, false, false, '=', false);
            let meant = crate::cql::stages::named::on_named(each_zero_or_one(stage_of), named);
            let goal = flow::behind(was.may(), meant);
            lemma_kv_step(flow.plan.formal(), plans, flow.shape(query), was.may(), query, cols, says, from@, over, names_set, key_texts, prefix, named);
            lemma_behind_closed(was.may(), meant);
            flow.said@ = goal;
        }
    }

    /// [`Lowerer::kv_step`] where no later stage reads a field that it writes: the filter
    /// alone.
    #[verus_spec(
        with
            Ghost(over): Ghost<bool>,
            Ghost(named): Ghost<Named>,
            Ghost(prefix): Ghost<Text>,
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            from@.len() > 0,
            prefix.len() == 0 || (prefix.len() >= 2 && prefix.last() == '.'),
            covers(Seq::empty(), Seq::empty(), prefix, named),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            final(flow).may() == flow::behind(
                old(flow).may(),
                crate::cql::stages::named::on_named(
                    each_zero_or_one(kv_gives(pre_of(prefix), from@, over, false, false, '=', false)),
                    named,
                ),
            ),
    )]
    fn kv_nothing(&mut self, flow: &mut Flow, from: &str, stage: usize, at: ByteSpan) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost cols = was.cols.layout();
            let ghost says: spec_fn(Asked) -> bool = |q: Asked|
                second(q.env, open_name("kv_zero"@)) ==> formal::as_text(field(q, from@)) is Some;
        }
        let text = self.kv_text(from, &flow.cols, at);
        self.kv_filter(flow, from, &text, at);
        self.s
            .leave_out(at, "no later stage reads a field that it writes");
        wide::open(&mut flow.cols.open, stage, Names::new());
        proof! {
            let passed = flow::behind(was.may(), passing(query, cols, says));
            let to = set_to(from@, over, Seq::empty(), Seq::empty());
            let does = made_by(to);
            assert forall|g: Ground, x: Event, y: Event| #[trigger] does(g, x, y) <==> y == x by {
                assert(to(g, x) =~= x);
            }
            lemma_behind_closed(was.may(), passing(query, cols, says));
            lemma_unchanged(passed, does);
            let stage_of = kv_gives(pre_of(prefix), from@, over, false, false, '=', false);
            let meant = crate::cql::stages::named::on_named(each_zero_or_one(stage_of), named);
            let goal = flow::behind(was.may(), meant);
            lemma_kv_step(flow.plan.formal(), plans, flow.shape(query), was.may(), query, cols, says, from@, over, Seq::empty(), Seq::empty(), prefix, named);
            lemma_behind_closed(was.may(), meant);
            flow.said@ = goal;
        }
    }

    /// The text of the field that `kvParse()` reads.
    #[verus_spec(r =>
        requires
            from@.len() > 0,
        ensures
            text_is(self.plans(), self.query@, cols.layout(), r, from@),
    )]
    fn kv_text(&self, from: &str, cols: &Columns, at: ByteSpan) -> Term {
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

    /// The `map` of [`Lowerer::kv_step`].
    #[expect(
        clippy::too_many_arguments,
        reason = "what the proof of one column speaks of"
    )]
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            from@.len() > 0,
            text_is(self.plans(), self.query@, old(flow).cols.layout(), *text, from@),
            set@.len() == keys@.len(),
            forall|k: int|
                0 <= k < set@.len() ==> {
                    &&& (#[trigger] set@[k])@.len() > 0
                    &&& a_key(keys@[k]@)
                    &&& can_set(old(flow).cols.layout(), set@[k]@)
                },
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == flow::behind(
                old(flow).may(),
                flow::each_by(made_by(set_to(from@, over, columns_said(set@), texts_said(keys@)))),
            ),
    )]
    fn kv_put(
        &self,
        flow: &mut Flow,
        from: &str,
        text: &Term,
        set: &Vec<String>,
        keys: &Vec<String>,
        over: bool,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost names_set = columns_said(set@);
            let ghost key_texts = texts_said(keys@);
        }
        let pairs = Pairs::new(true, false);
        proof! {
            assert forall|k: int| 0 <= k < set@.len() implies (#[trigger] set@[k])@.len() > 0 && a_key(keys@[k]@) by {}
        }
        let fields = self.kv_fields(
            flow,
            from,
            text,
            set.as_slice(),
            keys.as_slice(),
            over,
            &pairs,
            at,
        );
        proof_decl! {
            let ghost says_of: ColumnsSay = |k: int|
                column_says(from@, set@[k]@, keys@[k]@, over);
            let ghost to = set_to(from@, over, names_set, key_texts);
            let ghost does = made_by(to);
        }
        proof! {
            let now = was.shape(query);
            assert(fields_of(fields@) =~= names_set);
            assert forall|k: int| 0 <= k < names_set.len() implies (#[trigger] names_set[k]).0.len() > 0 by {
                assert(set@[k]@.len() > 0);
            }
            assert forall|k: int| 0 <= k < names_set.len() implies #[trigger] says_of(k)
                == column_says(from@, names_set[k].0, key_texts[k], over) by {}
            lemma_writes(plans, now, from@, over, names_set, key_texts, says_of);
            assert forall|k: int| 0 <= k < fields@.len() implies {
                &&& can_set(was.cols.layout(), (#[trigger] fields@[k]).name@)
                &&& worth_there(plans, query, was.cols.layout(), fields@[k].value, says_of(k))
                &&& holds_field(plans, query, was.cols.layout(), says_of(k), fields@[k].number)
            } by {
                assert(fields@[k].name@ == set@[k]@);
                assert(can_set(was.cols.layout(), set@[k]@));
            }
        }
        proof_with! { Ghost(says_of), Ghost(does) }
        self.put_each(flow, at, fields);
    }

    /// The filter before the `map`: whether an event without the field is kept is the
    /// profile's `kv_zero`.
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
                    second(q.env, open_name("kv_zero"@)) ==> formal::as_text(field(q, from@)) is Some),
            ),
            final(flow).cols == old(flow).cols,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only its proof reads `from`")
    )]
    fn kv_filter(&self, flow: &mut Flow, from: &str, text: &Term, at: ByteSpan) {
        let tested = text.again();
        proof_decl! { let ghost of = tested; }
        let there = put(&self.s, Predicate::present(tested), at);
        let any = put(&self.s, Predicate::literal(Truth::True), at);
        let why = self.unknown("kv_zero");
        proof_decl! { let ghost (a, b) = (any.formal(), there.formal()); }
        let open = Predicate::open(&why, any, there);
        proof_decl! { let ghost made = open; }
        let passes = put(&self.s, open, at);
        proof_decl! {
            let ghost (names, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost says: spec_fn(Asked) -> bool = |q: Asked|
                second(q.env, open_name("kv_zero"@)) ==> formal::as_text(field(q, from@)) is Some;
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
