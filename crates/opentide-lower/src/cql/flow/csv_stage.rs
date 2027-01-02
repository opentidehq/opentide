//! A filter that drops only events without the field that `parseCsv()` reads, and a
//! `map` that sets its columns, are the stage of `parseCsv()`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, field, open_name};
#[cfg(verus_keep_ghost)]
use super::super::stages::named::on_named;
#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{
    csv_gives, csv_parts, csv_plain, csv_quoted, csv_read, each_zero_or_one,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{other_space, other_than, run, space};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{genuine, passing, row_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{assign_all, columns_set, fewer};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, text_of, there};
#[cfg(verus_keep_ghost)]
use super::columns::lemma_field_settled;
#[cfg(verus_keep_ghost)]
use super::csv_text::{bare_part, bare_parts, lemma_csv_bare, lemma_split_at};
#[cfg(verus_keep_ghost)]
use super::drops::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::fields_set::lemma_with_named;
#[cfg(verus_keep_ghost)]
use super::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::kv_stage::lemma_filtered_named;
#[cfg(verus_keep_ghost)]
use super::layouts::with_all;
#[cfg(verus_keep_ghost)]
use super::named::allows_alike;
#[cfg(verus_keep_ghost)]
use super::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, alike, all_alike, asked, behind, each_by, flows};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{trimmed_end, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::split;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;

verus! {

/// What the column at a place gets of a text where the pages say its values.
pub open spec fn part_value(parts: Seq<Text>, i: int, exclude_empty: bool) -> Value {
    if 0 <= i < parts.len() && !(exclude_empty && parts[i].len() == 0) {
        Value::Str(parts[i])
    } else {
        Value::Missing
    }
}

/// What it gets where no page says them: LogScale's answer, which is some function of
/// the text and the options.
pub uninterp spec fn csv_rest(
    e: Env,
    t: Text,
    i: int,
    delimiter: char,
    trim: bool,
    exclude_empty: bool,
) -> Value;

/// Whether a text has a quote.
pub open spec fn has_quote(t: Text) -> bool {
    exists|i: int| 0 <= i < t.len() && #[trigger] t[i] == '"'
}

/// The characters that the first trim takes: a plain space.
pub open spec fn blank() -> spec_fn(char) -> bool {
    |c: char| " "@.contains(c)
}

/// What the lowering trims of a part: the plain spaces around it, and then what
/// Unicode holds for white space.
pub open spec fn trimmed(part: Text) -> Text {
    let uni = |c: char| unicode_space(c);
    trimmed_end(
        trimmed_start(trimmed_end(trimmed_start(part, blank()), blank()), uni),
        uni,
    )
}

/// What the column at a place gets of a text without a quote: the text is split at
/// the delimiter.
pub open spec fn bare_value(
    t: Text,
    i: int,
    delimiter: char,
    trim: bool,
    exclude_empty: bool,
) -> Value {
    let parts = split(t, seq![delimiter]);
    if 0 <= i < parts.len() {
        let v = if trim {
            trimmed(parts[i])
        } else {
            parts[i]
        };
        if exclude_empty && v.len() == 0 {
            Value::Missing
        } else {
            Value::Str(v)
        }
    } else {
        Value::Missing
    }
}

/// What it gets of a text with a quote.
pub open spec fn quoted_value(
    e: Env,
    t: Text,
    i: int,
    delimiter: char,
    trim: bool,
    exclude_empty: bool,
) -> Value {
    if csv_plain(t, delimiter, trim) && csv_read(t, delimiter, trim) is Some {
        part_value(
            csv_parts(
                csv_read(t, delimiter, trim)->0,
                second(e, open_name("csv_quoted"@)),
            ),
            i,
            exclude_empty,
        )
    } else {
        csv_rest(e, t, i, delimiter, trim, exclude_empty)
    }
}

/// What `parseCsv()` gives the column at a place, from the field it reads.
pub open spec fn csv_column_value(
    e: Env,
    of: Option<Text>,
    i: int,
    delimiter: char,
    trim: bool,
    exclude_empty: bool,
) -> Value {
    match of {
        None => Value::Missing,
        Some(t) => if has_quote(t) {
            quoted_value(e, t, i, delimiter, trim, exclude_empty)
        } else {
            bare_value(t, i, delimiter, trim, exclude_empty)
        },
    }
}

/// A run of plain spaces at the start is what the first trim takes.
proof fn lemma_blank_start(s: Text)
    ensures
        trimmed_start(s, blank()) == s.skip(run(s, space()) as int),
    decreases s.len(),
{
    reveal_strlit(" ");
    assert forall|c: char| #[trigger] blank()(c) == (c == ' ') by {
        if c == ' ' {
            assert(" "@[0] == ' ');
        }
    }
    if s.len() > 0 && s[0] == ' ' {
        lemma_blank_start(s.skip(1));
        assert(blank()(s[0]));
        assert(space()(s[0]));
        let k = run(s.skip(1), space());
        lemma_run_short(s.skip(1), space());
        assert(s.skip(1).skip(k as int) =~= s.skip(1 + k as int));
    } else {
        if s.len() > 0 {
            assert(!blank()(s[0]));
            assert(!space()(s[0]));
        }
        assert(s.skip(0) =~= s);
    }
}

proof fn lemma_run_short(s: Text, of: spec_fn(char) -> bool)
    ensures
        run(s, of) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 && of(s[0]) {
        lemma_run_short(s.skip(1), of);
    }
}

/// What a trim leaves is a piece of the text, and ends in no character that it takes.
proof fn lemma_trimmed_end(s: Text, of: spec_fn(char) -> bool)
    ensures
        trimmed_end(s, of).len() <= s.len(),
        trimmed_end(s, of) =~= s.take(trimmed_end(s, of).len() as int),
        trimmed_end(s, of).len() > 0 ==> !of(trimmed_end(s, of).last()),
    decreases s.len(),
{
    if s.len() > 0 && of(s.last()) {
        lemma_trimmed_end(s.drop_last(), of);
        let n = trimmed_end(s, of).len() as int;
        assert(s.drop_last().take(n) =~= s.take(n));
    }
}

/// Where the only white space is the plain space, the two trims of a part are the
/// value that the pages give it.
proof fn lemma_trimmed(part: Text)
    requires
        forall|i: int| 0 <= i < part.len() ==> !other_space(#[trigger] part[i]),
    ensures
        trimmed(part) == bare_part(part, true),
{
    reveal_strlit(" ");
    assert forall|c: char| #[trigger] blank()(c) == space()(c) by {
        if c == ' ' {
            assert(" "@[0] == ' ');
        }
    }
    assert(blank() =~= space());
    lemma_blank_start(part);
    let k = run(part, space());
    lemma_run_short(part, space());
    let from = part.skip(k as int);
    let r = trimmed_end(from, space());
    lemma_trimmed_end(from, space());
    let uni = |c: char| unicode_space(c);
    if r.len() > 0 {
        lemma_run_ends(part, space());
        assert(r[0] == from[0]);
        assert(from[0] == part[k as int]);
        assert(!other_space(part[k as int]));
        assert(!uni(r[0]));
        let last = r.len() - 1;
        assert(r[last] == part[k + last]);
        assert(!other_space(part[k + last]));
        assert(!uni(r.last()));
    }
    assert(trimmed_start(r, uni) == r);
    assert(trimmed_end(r, uni) == r);
}

proof fn lemma_run_ends(s: Text, of: spec_fn(char) -> bool)
    ensures
        run(s, of) < s.len() ==> !of(s[run(s, of) as int]),
    decreases s.len(),
{
    if s.len() > 0 && of(s[0]) {
        lemma_run_ends(s.skip(1), of);
        lemma_run_short(s.skip(1), of);
    }
}

/// Every character of a part of a split text is one of the text.
proof fn lemma_parts_plain(s: Text, delimiter: char)
    requires
        forall|i: int| 0 <= i < s.len() ==> !other_space(#[trigger] s[i]),
    ensures
        forall|p: int, i: int|
            0 <= p < split(s, seq![delimiter]).len() && 0 <= i < split(s, seq![delimiter])[p].len()
                ==> !other_space(#[trigger] split(s, seq![delimiter])[p][i]),
    decreases s.len(),
{
    let k = run(s, other_than(delimiter));
    lemma_run_short(s, other_than(delimiter));
    lemma_split_at(s, delimiter);
    if k < s.len() {
        let rest = s.skip(k + 1 as int);
        assert forall|i: int| 0 <= i < rest.len() implies !other_space(#[trigger] rest[i]) by {
            assert(rest[i] == s[k + 1 + i]);
        }
        lemma_parts_plain(rest, delimiter);
    }
    let parts = split(s, seq![delimiter]);
    assert forall|p: int, i: int| 0 <= p < parts.len() && 0 <= i < parts[p].len() implies !other_space(
        #[trigger] parts[p][i],
    ) by {
        if k < s.len() {
            if p == 0 {
                assert(parts[0] =~= s.take(k as int));
                assert(parts[p][i] == s[i]);
            } else {
                assert(parts[p] == split(s.skip(k + 1 as int), seq![delimiter])[p - 1]);
            }
        } else {
            assert(parts[p] =~= s);
        }
    }
}

/// The columns, none of them known to hold a number.
pub open spec fn csv_fields(columns: Seq<Text>) -> Seq<(Text, bool)> {
    columns.map_values(|c: Text| (c, false))
}

/// What the `map` leaves of an event.
pub open spec fn csv_to(
    from: Text,
    columns: Seq<Text>,
    delimiter: char,
    exclude_empty: bool,
    trim: bool,
) -> spec_fn(Ground, Event) -> Event {
    |g: Ground, x: Event|
        with_all(
            x,
            csv_fields(columns),
            Seq::new(
                columns.len(),
                |k: int|
                    or_else(
                        csv_column_value(
                            g.env,
                            formal::as_text(x(from)),
                            k,
                            delimiter,
                            trim,
                            exclude_empty,
                        ),
                        x(columns[k]),
                    ),
            ),
        )
}

/// What a field holds once several, each of its own name, are assigned.
proof fn lemma_assigned(e: Event, to: Seq<(Text, Value)>, name: Text)
    requires
        forall|i: int, j: int|
            0 <= i < j < to.len() ==> (#[trigger] to[i]).0 != (#[trigger] to[j]).0,
    ensures
        forall|i: int|
            0 <= i < to.len() && (#[trigger] to[i]).0 == name ==> assign_all(e, to)(name)
                == or_else(to[i].1, e(name)),
        (forall|i: int| 0 <= i < to.len() ==> (#[trigger] to[i]).0 != name) ==> assign_all(e, to)(
            name,
        ) == e(name),
    decreases to.len(),
{
    if to.len() > 0 {
        let less = to.drop_last();
        lemma_assigned(e, less, name);
        let (f, v) = to.last();
        let last = to.len() - 1;
        assert(to[last] == (f, v));
        assert forall|i: int| 0 <= i < to.len() && (#[trigger] to[i]).0 == name implies assign_all(
            e,
            to,
        )(name) == or_else(to[i].1, e(name)) by {
            if i == last {
                assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]).0
                    != name by {
                    assert(less[k] == to[k]);
                    assert(to[k].0 != to[last].0);
                }
            } else {
                assert(less[i] == to[i]);
                assert(to[i].0 != to[last].0);
            }
        }
        if forall|i: int| 0 <= i < to.len() ==> (#[trigger] to[i]).0 != name {
            assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]).0 != name by {
                assert(less[k] == to[k]);
            }
            assert(to[last].0 != name);
        }
    }
}

/// What the `map` leaves of an event is what the stage may give for it.
proof fn lemma_csv_allows(
    g: Ground,
    x: Event,
    from: Text,
    columns: Seq<Text>,
    delimiter: char,
    exclude_empty: bool,
    trim: bool,
)
    requires
        from.len() > 0,
        columns.no_duplicates(),
        forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).len() > 0,
        x(from) is Missing || formal::as_text(x(from)) is Some,
    ensures
        allows_alike(
            csv_gives(from, columns, delimiter, exclude_empty, trim),
            csv_to(from, columns, delimiter, exclude_empty, trim),
            |name: Text| true,
            g,
            x,
        ),
{
    let gives = csv_gives(from, columns, delimiter, exclude_empty, trim);
    let to = csv_to(from, columns, delimiter, exclude_empty, trim);
    let fields = csv_fields(columns);
    let made = to(g, x);
    let values = Seq::new(
        columns.len(),
        |k: int|
            or_else(
                csv_column_value(
                    g.env,
                    formal::as_text(x(from)),
                    k,
                    delimiter,
                    trim,
                    exclude_empty,
                ),
                x(columns[k]),
            ),
    );
    assert(made == with_all(x, fields, values));
    crate::cql::flow::sort_terms::lemma_one_one(x(from));
    let s = text_of(x(from));
    if !there(x(from)) {
        assert(formal::as_text(x(from)) is None);
        assert forall|name: Text| name.len() > 0 implies #[trigger] made(name) == x(name) by {
            lemma_with_named(x, fields, values, name);
        }
        assert(made =~= x) by {
            assert forall|name: Text| #[trigger] made(name) == x(name) by {
                lemma_with_named(x, fields, values, name);
            }
        }
        assert(gives(g, x, Some(made)));
    } else if csv_plain(s, delimiter, trim) && csv_read(s, delimiter, trim) is Some {
        let parts = csv_parts(csv_read(s, delimiter, trim)->0, csv_quoted(g));
        let list = Seq::new(
            fewer(columns.len(), parts.len()),
            |i: int|
                (
                    columns[i],
                    if exclude_empty && parts[i].len() == 0 {
                        Value::Missing
                    } else {
                        Value::Str(parts[i])
                    },
                ),
        );
        let y = columns_set(x, columns, parts, exclude_empty);
        assert(y == assign_all(x, list));
        if !has_quote(s) {
            let bare = bare_parts(s, delimiter, trim);
            lemma_csv_bare(s, delimiter, trim, csv_quoted(g));
            assert(parts =~= bare);
            if trim {
                lemma_parts_plain(s, delimiter);
            }
        }
        assert forall|k: int| 0 <= k < columns.len() implies #[trigger] csv_column_value(
            g.env,
            Some(s),
            k,
            delimiter,
            trim,
            exclude_empty,
        ) == part_value(parts, k, exclude_empty) by {
            if !has_quote(s) {
                let of = split(s, seq![delimiter]);
                assert(parts.len() == of.len());
                if k < of.len() {
                    assert(parts[k] == bare_part(of[k], trim));
                    if trim {
                        assert forall|i: int| 0 <= i < of[k].len() implies !other_space(
                            #[trigger] of[k][i],
                        ) by {}
                        lemma_trimmed(of[k]);
                    }
                }
            }
        }
        assert(gives(g, x, Some(y)));
        assert(formal::as_text(x(from)) == Some(s));
        assert forall|name: Text| name.len() > 0 implies #[trigger] y(name) == made(name) by {
            lemma_with_named(x, fields, values, name);
            assert forall|i: int, j: int| 0 <= i < j < list.len() implies (#[trigger] list[i]).0
                != (#[trigger] list[j]).0 by {
                assert(columns[i] != columns[j]);
            }
            lemma_assigned(x, list, name);
            if exists|k: int| 0 <= k < columns.len() && columns[k] == name {
                let k = choose|k: int| 0 <= k < columns.len() && columns[k] == name;
                assert(fields[k].0 == name);
                let i = super::maps::last_of(
                    super::layouts::columns_of(fields),
                    crate::cql::meaning::column_of(name),
                );
                assert(i >= 0);
                assert(columns[i] == name);
                assert(i == k);
                assert(made(name) == values[k]);
                if k < list.len() {
                    assert(list[k].0 == name);
                }
            } else {
                assert forall|i: int| 0 <= i < list.len() implies (#[trigger] list[i]).0
                    != name by {
                    assert(columns[i] != name);
                }
                let i = super::maps::last_of(
                    super::layouts::columns_of(fields),
                    crate::cql::meaning::column_of(name),
                );
                if i >= 0 {
                    assert(fields[i].0 == name);
                }
            }
        }
    } else {
        assert forall|name: Text|
            name.len() > 0 && !columns.to_set().contains(name) implies #[trigger] made(name) == x(
            name,
        ) by {
            lemma_with_named(x, fields, values, name);
            let i = super::maps::last_of(
                super::layouts::columns_of(fields),
                crate::cql::meaning::column_of(name),
            );
            if i >= 0 {
                assert(fields[i].0 == name);
                assert(columns.contains(name));
            }
        }
        assert(gives(g, x, Some(made)));
    }
}

/// The filter and the `map` are `parseCsv()`.
pub proof fn lemma_csv_stage(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    query: Text,
    cols: Layout,
    says: spec_fn(Asked) -> bool,
    from: Text,
    columns: Seq<Text>,
    delimiter: char,
    exclude_empty: bool,
    trim: bool,
)
    requires
        from.len() > 0,
        columns.no_duplicates(),
        forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).len() > 0,
        forall|q: Asked|
            #![trigger says(q)]
            says(q) == (second(q.env, open_name("csv_zero"@)) ==> formal::as_text(
                field(q, from),
            ) is Some),
        flows(
            j,
            names,
            s,
            behind(
                behind(may, passing(query, cols, says)),
                each_by(made_by(csv_to(from, columns, delimiter, exclude_empty, trim))),
            ),
        ),
    ensures
        flows(
            j,
            names,
            s,
            behind(may, each_zero_or_one(csv_gives(from, columns, delimiter, exclude_empty, trim))),
        ),
{
    let gives = csv_gives(from, columns, delimiter, exclude_empty, trim);
    let to = csv_to(from, columns, delimiter, exclude_empty, trim);
    let named = |name: Text| true;
    assert forall|g: Ground, x: Event|
        #![trigger genuine(g, query, cols, x)]
        genuine(g, query, cols, x) implies if says(asked(g, query, cols, row_of(x))) {
        allows_alike(gives, to, named, g, x)
    } else {
        gives(g, x, None)
    } by {
        let q = asked(g, query, cols, row_of(x));
        lemma_field_settled(g, query, cols, row_of(x), from);
        assert(x(from) == field(q, from));
        crate::cql::flow::sort_terms::lemma_one_one(x(from));
        assert(x(from) is Missing || formal::as_text(x(from)) is Some);
        if says(q) {
            lemma_csv_allows(g, x, from, columns, delimiter, exclude_empty, trim);
        } else {
            assert(formal::as_text(x(from)) is None);
            assert(!there(x(from)));
        }
    }
    assert forall|g: Ground, a: Event, b: Event|
        #![trigger to(g, a), to(g, b)]
        alike(a, b) implies alike(to(g, a), to(g, b)) by {
        assert(a(from) == b(from));
        assert(Seq::new(
            columns.len(),
            |k: int|
                or_else(
                    csv_column_value(
                        g.env,
                        formal::as_text(a(from)),
                        k,
                        delimiter,
                        trim,
                        exclude_empty,
                    ),
                    a(columns[k]),
                ),
        ) =~= Seq::new(
            columns.len(),
            |k: int|
                or_else(
                    csv_column_value(
                        g.env,
                        formal::as_text(b(from)),
                        k,
                        delimiter,
                        trim,
                        exclude_empty,
                    ),
                    b(columns[k]),
                ),
        )) by {
            assert forall|k: int| 0 <= k < columns.len() implies a(#[trigger] columns[k]) == b(
                columns[k],
            ) by {
                assert(columns[k].len() > 0);
            }
        }
    }
    lemma_filtered_named(j, names, s, may, query, cols, says, to, gives, named);
    let narrow = behind(may, on_named(each_zero_or_one(gives), named));
    let wide = behind(may, each_zero_or_one(gives));
    assert forall|g: Ground, out: super::super::stages::Events| #[trigger]
        narrow(g, out) implies wide(g, out) by {
        let (before, mid) = choose|
            before: super::super::stages::Events,
            mid: super::super::stages::Events,
        | #[trigger]
            may(g, before) && #[trigger] on_named(each_zero_or_one(gives), named)(g, before, mid)
                && all_alike(mid, out);
        let made = choose|made: super::super::stages::Events| #[trigger]
            each_zero_or_one(gives)(g, before, made) && super::super::stages::named::agree_on(
                made,
                mid,
                named,
            );
        assert(all_alike(made, out)) by {
            assert forall|i: int| 0 <= i < made.len() implies alike(
                #[trigger] made[i],
                #[trigger] out[i],
            ) by {
                assert(alike(mid[i], out[i]));
                assert forall|name: Text| name.len() > 0 implies #[trigger] made[i](name) == out[i](
                    name,
                ) by {
                    assert(named(name));
                    assert(made[i](name) == mid[i](name));
                    assert(mid[i](name) == out[i](name));
                }
            }
        }
    }
    lemma_weaker(j, names, s, narrow, wide);
}

} // verus!
