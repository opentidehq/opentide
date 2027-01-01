//! `T | search "word"` (#5243): the filter that the lowering makes of a word alone allows what
//! KQL's meaning does ([`super::meaning::tables::finds`]).
//!
//! What is covered is one word as the whole of what is looked for, where nobody reads
//! `$table` ([`tags`]) and the rows have no field but their columns' ([`of_plain`]). The walk
//! keeps `$table` under that name, which is the module's own and no part of a result, so what it
//! holds is left open and a query that writes the name is not covered.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, as_map};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{self, staying};
use opentide_semantics::value::{Record, Text, Value, column, one, over, with};
use vstd::prelude::*;
use vstd::utf8::is_ascii_chars;

use super::Kql;
use super::frame::known;
use super::meaning::tables::finds::{
    alone_at, alone_by, alone_rows, each_noted, noted_rows, tag_first, tags, text_alone,
};
use super::meaning::tables::on_row;
use super::meaning::tables::rows::{
    alike_rows, as_read, has_column, picks, read_as, row_by_row, then, with_rows,
};
use super::meaning::texts::{number_searched, star};
use super::meaning::values::asks;
use super::meaning::{Asked, Tabled, found, kept_as};
use super::sourced::lemma_map_read;
use super::staged::{
    after_stage, after_stages, all_fit, at_work, bare, bare_rows, carries, fits_row, gives,
    gives_so, kept_of, lemma_sifted_rows, runs, sees, stands, walks_stage,
};
use super::starred::{has_texts, is_told, is_told_row, is_word, of_plain};
use super::tagged::{is_map, lemma_tag_first};
use super::tree::{Argument, Call, Called, Does, Expr, Gives, Item, Says, Set, Stage};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Plan, Predicate, Term, Value as _};
use crate::made::{dressed, says, says_plan, says_term};
use crate::profile::RowsSay;
use crate::told::applied::{lemma_with_in_order, lemma_with_map};
use crate::told::exact::{comes_to, heard, lemma_dressed_may, may_be, sifted};
use crate::told::outcomes::just;
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::{gives as told_gives, lemma_all_stay, lemma_plain_gives};

verus! {

/// Whether the walk takes a text alone for a word: one that is not empty, of ASCII and with no
/// `*`, as [`super::searched::is_lone_word`] answers.
pub(in crate::kql) uninterp spec fn lone_word(s: Text) -> bool;

/// Whether the proof covers a `search` for this, over the rows of a table: a word alone, a
/// table whose row is tested whole ([`is_told_row`]), and each row that may come has no field but
/// its columns'. Where the lowering doesn't know what to call the rows, `$table` is a box, which
/// may stop a run: that is not covered.
pub(in crate::kql) open spec fn covers_searched(
    q: Asked,
    t: Tabled,
    exact: bool,
    e: Expr,
    called: Called,
) -> bool {
    &&& !tags(q)
    &&& is_told_row(t.columns, t.open)
    &&& !(called is Unsaid)
    &&& text_alone(e) matches Some(s) && lone_word(s) && is_word(alone_by(exact), s)
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> of_plain(
            #[trigger] on_row(q, t, rows[i]),
        )
}

/// Whether an expression reads no column but by its name: it has no `*`.
pub(in crate::kql) open spec fn names_all(e: Expr) -> bool
    decreases e, 1nat,
{
    match e.says {
        Says::Star => false,
        Says::All(of) => forall|i: int| 0 <= i < of@.len() ==> names_all(#[trigger] of@[i]),
        Says::Any(of) => forall|i: int| 0 <= i < of@.len() ==> names_all(#[trigger] of@[i]),
        Says::Not(c) => call_names_all(c),
        Says::Compare(_, a, b) => names_all(*a) && names_all(*b),
        Says::Among(_, a, set) => names_all(*a) && match set {
            Set::Listed(of) => forall|i: int| 0 <= i < of@.len() ==> names_all(#[trigger] of@[i]),
            Set::Table(_) => true,
        },
        Says::Between(_, a, b, c) => names_all(*a) && names_all(*b) && names_all(*c),
        Says::Chain(a, of) => names_all(*a) && forall|i: int|
            0 <= i < of@.len() ==> names_all((#[trigger] of@[i]).1),
        Says::Minus(a) => names_all(*a),
        Says::Plus(a) => names_all(*a),
        Says::Member(a, _) => names_all(*a),
        Says::Index(a, b) => names_all(*a) && names_all(*b),
        Says::Call(c) => call_names_all(c),
        Says::Name(_) | Says::Scalar(_) | Says::Literal(_) | Says::Dynamic(_) => true,
        Says::Side(..) | Says::Unread(_) => false,
    }
}

/// The same of a call's arguments.
pub(in crate::kql) open spec fn call_names_all(c: Call) -> bool
    decreases c, 0nat,
{
    forall|i: int|
        0 <= i < c.args@.len() ==> match #[trigger] c.args@[i] {
            Argument::Of(a) => names_all(a),
            _ => false,
        }
}

/// The same of the values of a stage's items.
pub(in crate::kql) open spec fn items_name_all(items: Seq<Item>) -> bool {
    forall|i: int|
        0 <= i < items.len() ==> match (#[trigger] items[i]).gives {
            Gives::Named(_, Some(e)) => names_all(e),
            Gives::Unnamed(e) => names_all(e),
            _ => false,
        }
}

/// Whether a stage reads each column by its name, so that it gives the same whatever `$table` holds
/// where that is left open ([`Tabled::untold`]).
pub(in crate::kql) open spec fn looks_by_name(s: Stage) -> bool {
    match s.is {
        Does::Where(Some(e)) => names_all(e),
        Does::Extend(items) => items_name_all(items@),
        Does::Project(items) => items_name_all(items@),
        Does::Summarize(aggs, keys) => items_name_all(aggs@) && items_name_all(keys@),
        Does::Distinct(star, _) => !star,
        Does::Fewer(..)
        | Does::Reorder
        | Does::Rename(_)
        | Does::Count(_)
        | Does::Take(..)
        | Does::Render
        | Does::As(..)
        | Does::Listed(_) => true,
        _ => false,
    }
}

/// Whether each stage has every column before it that Kusto looks in: where what `$table` holds
/// is left open since a `search` before it, it looks by name. Measured (Kusto emulator, 2027-01-01): `T | search "q" |
/// search "search_arg0"` gives the rows, and `union T, T | search "q" | distinct *` one for each table.
pub(in crate::kql) open spec fn sees_all(q: Asked, from: Tabled, stages: Seq<Stage>) -> bool {
    forall|i: int|
        0 <= i < stages.len() && after_stages(q, from, stages, i as nat).untold ==> looks_by_name(
            #[trigger] stages[i],
        )
}

/// A second `search` is not covered after one that added `$table` and left open what it holds.
proof fn check_a_second_search_is_left_out(q: Asked, from: Tabled, stages: Seq<Stage>)
    requires
        stages.len() == 2,
        stages[0].is is Search && stages[1].is is Search,
        !tags(q) && !has_column(from.columns, "$table"@),
    ensures
        !sees_all(q, from, stages),
{
    reveal_with_fuel(after_stages, 2);
    assert(after_stages(q, from, stages, 1).untold);
}

/// Whether a test of the row is the search for this word, whatever the terms are of.
pub(in crate::kql) open spec fn word_says(
    rows: RowsSay,
    exact: bool,
    s: Text,
    r: Predicate,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        q.rows == rows && #[trigger] asks(q, w, at) && of_plain(q) && has_texts(q.columns)
            && is_word(alone_by(exact), s) ==> may_be(
            w,
            r,
            at,
            star(q, alone_by(exact), just(Value::Str(s)), Type::Str, Some(Value::Str(s))),
        )
}

/// Where a test is, and how it was written, changes nothing of what it says.
pub(in crate::kql) proof fn lemma_word_says_dressed(
    rows: RowsSay,
    exact: bool,
    s: Text,
    from: Predicate,
    of: Predicate,
)
    requires
        word_says(rows, exact, s, from),
        dressed(of.formal(), from.formal()),
    ensures
        word_says(rows, exact, s, of),
{
    assert forall|q: Asked, w: World, at: Scope|
        q.rows == rows && #[trigger] asks(q, w, at) && of_plain(q) && has_texts(q.columns)
            && is_word(alone_by(exact), s) implies may_be(
        w,
        of,
        at,
        star(q, alone_by(exact), just(Value::Str(s)), Type::Str, Some(Value::Str(s))),
    ) by {
        lemma_dressed_may(
            w,
            of,
            from,
            at,
            star(q, alone_by(exact), just(Value::Str(s)), Type::Str, Some(Value::Str(s))),
        );
    }
}

/// What the rows of an outcome are read as is one of the outcomes.
proof fn lemma_read_itself(
    stored: Map<Text, Text>,
    may: spec_fn(Fate<Seq<Record>>) -> bool,
    f: Fate<Seq<Record>>,
)
    requires
        may(f),
    ensures
        as_read(stored, may)(f),
{
    assert(read_as(stored, may, f, f));
}

/// A filter whose predicate is the search for the word gives what the meaning allows, at one
/// place.
proof fn lemma_kept_here(
    q: Asked,
    t: Tabled,
    exact: bool,
    e: Expr,
    called: Called,
    s: Text,
    meets: Predicate,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        covers_searched(q, t, exact, e, called),
        text_alone(e) == Some(s),
        word_says(q.rows, exact, s, meets),
        sees(q, w),
        bare(at),
        p matches means_as::Plan::Filter { input, condition } && gives_so(
            q,
            t,
            w,
            *input,
            at.part(0),
        ) && says(meets.formal(), condition),
    ensures
        gives_so(q, with_rows(t, then(t.may, alone_rows(q, t, exact, s))), w, p, at),
{
    let found = then(t.may, alone_rows(q, t, exact, s));
    let after = with_rows(t, found);
    if let means_as::Plan::Filter { input, condition } = p {
        let before = table(w, *input, at.part(0));
        let may = |i: int|
            star(
                on_row(q, t, bare_rows(before->Ok_0)[i]),
                alone_by(exact),
                just(Value::Str(s)),
                Type::Str,
                Some(Value::Str(s)),
            );
        if let Ok(rows) = before {
            let of = bare_rows(rows);
            assert forall|i: int| 0 <= i < rows.len() implies comes_to(
                w,
                condition,
                at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                may(i),
            ) by {
                let here = at.part(9).on(i as nat, rows[i].row);
                let one = on_row(q, t, of[i]);
                assert(of[i] == rows[i].row);
                assert(of_plain(one));
                assert(has_texts(one.columns));
                assert(asks(one, w, here));
                assert(may_be(w, meets, here, may(i)));
            }
        }
        crate::told::exact::lemma_filter_comes_on(w, p, at, may);
        match before {
            Err(stop) => {
                let g = Err::<Seq<Record>, Stop>(stop);
                assert((t.may)(g));
                assert(found(g));
            },
            Ok(rows) => {
                let of = bare_rows(rows);
                let said = heard(w, condition, at.part(9), rows);
                let pick = kept_of(of, said);
                lemma_sifted_rows(q, t, rows, said, rows.len());
                assert(rows.take(rows.len() as int) =~= rows);
                assert(said.take(rows.len() as int) =~= said);
                let one = alone_at(q, t, exact, s, of);
                assert forall|i: int| 0 <= i < of.len() implies one(i, #[trigger] pick(i)) by {
                    assert(may(i)(said[i]));
                }
                let f = opentide_semantics::env::each_row(of.len(), pick);
                assert(picks(of.len(), one, pick, f));
                assert(row_by_row(of.len(), one)(f));
                let g = Ok::<Seq<Record>, Stop>(of);
                assert((t.may)(g));
                assert(found(f));
                if let Ok(kept) = sifted(rows, said) {
                    assert forall|i: int| 0 <= i < bare_rows(kept).len() implies fits_row(
                        q,
                        after,
                        #[trigger] bare_rows(kept)[i],
                    ) by {
                        assert(fits_row(q, t, bare_rows(kept)[i]));
                    }
                }
            },
        }
    }
}

/// What the column `$table` of a row is set to.
pub(in crate::kql) open spec fn note_of(called: Called, row: Record) -> Value {
    match called {
        Called::Table(name) | Called::Named(name) => Value::Str(name@),
        _ => one(column(Value::Map(row), "$source"@)),
    }
}

/// Whether a term is that.
pub(in crate::kql) open spec fn notes(of: Term, called: Called) -> bool {
    forall|x: means_as::Term| #[trigger]
        says_term(of.formal(), x) ==> x == match called {
            Called::Table(name) | Called::Named(name) => means_as::Term::Const(Value::Str(name@)),
            _ => means_as::Term::Field("$source"@, None),
        }
}

/// The name of the column has one `$`, and no other column of a table has one.
proof fn lemma_no_tag(columns: Seq<(Text, Type)>, open: bool)
    requires
        is_told_row(columns, open),
    ensures
        !has_column(columns, "$table"@),
        tag_first(columns, "$table"@) == seq![("$table"@, Type::Str)] + columns,
{
    reveal_strlit("$");
    reveal_strlit("$table");
    assert("$table"@.take(1) =~= "$"@);
    if has_column(columns, "$table"@) {
        let k = choose|k: int| 0 <= k < columns.len() && (#[trigger] columns[k]).0 == "$table"@;
        assert(is_told(columns[k].0, columns[k].1));
    }
    lemma_tag_first(columns, "$table"@);
}

/// A row with the column fits the table that has it, where nobody writes its name.
proof fn lemma_noted_fits(q: Asked, t: Tabled, u: Tabled, row: Record, v: Value)
    requires
        fits_row(q, t, row),
        !tags(q),
        t.stored == Map::<Text, Text>::empty(),
        u.stored == t.stored,
        u.columns == seq![("$table"@, Type::Str)] + t.columns,
    ensures
        fits_row(q, u, with(row, "$table"@, v)),
{
    let tag = "$table"@;
    reveal_strlit("$table");
    lemma_with_in_order(row, tag, v);
    lemma_with_map(row, tag, v);
    assert(u.columns.drop_first() =~= t.columns);
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        with(row, tag, v),
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(with(row, tag, v))[kept_as(u.stored, name)],
    ) is Missing) by {
        assert(name != tag);
        assert(found(t.columns, name) == Some(Type::Str));
        assert(doubled(name) != tag) by {
            if name.len() > 0 && name[0] == '$' {
                assert(doubled(name)[1] == '$');
                assert(tag[1] == 't');
            }
        }
    }
}

/// Rows with the column set are what the meaning allows once the rows are found.
proof fn lemma_noted_here(
    q: Asked,
    t: Tabled,
    called: Called,
    note: Term,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        !tags(q),
        is_told_row(t.columns, t.open),
        t.stored == Map::<Text, Text>::empty(),
        notes(note, called),
        p matches means_as::Plan::Map { input, set, keep, drop } && gives_so(
            q,
            t,
            w,
            *input,
            at.part(0),
        ) && keep is None && drop.names.len() == 0 && drop.like.len() == 0 && set.len() == 1
            && set[0].0 == "$table"@ && says_term(note.formal(), set[0].1),
    ensures
        gives_so(q, noted(t), w, p, at),
{
    let tag = "$table"@;
    let u = noted(t);
    let made = then(t.may, noted_rows(tag));
    lemma_no_tag(t.columns, t.open);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let values = |row: Record| seq![note_of(called, row)];
        let good = |row: Record| true;
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] told_gives(
            w,
            set[k].1,
            here,
            values(here.row)[k],
        ) by {
            lemma_plain_gives(w, set[0].1, here, note_of(called, here.row));
        }
        lemma_map_on(w, p, at, values, good);
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                let g = Err::<Seq<Record>, Stop>(stop);
                assert((t.may)(g));
                assert(made(g));
                lemma_read_itself(t.stored, made, g);
            },
            Ok(before) => {
                let had = bare_rows(before);
                let after = bare_rows(table(w, p, at)->Ok_0);
                let vs = had.map_values(|row: Record| note_of(called, row));
                assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i] == with(
                    had[i],
                    tag,
                    vs[i],
                ) && fits_row(q, u, after[i]) by {
                    let row = before[i].row;
                    assert(had[i] == row);
                    lemma_one_set(row, set, keep, drop, tag, vs[i]);
                    assert(fits_row(q, t, had[i]));
                    lemma_noted_fits(q, t, u, row, vs[i]);
                }
                let g = Ok::<Seq<Record>, Stop>(had);
                let f = Ok::<Seq<Record>, Stop>(after);
                assert(after =~= Seq::new(had.len(), |i: int| with(had[i], tag, vs[i])));
                assert(each_noted(had, tag, vs, f));
                assert((t.may)(g));
                assert(noted_rows(tag)(had)(f));
                assert(made(f));
                lemma_read_itself(t.stored, made, f);
            },
        }
    }
}

/// A row on which one column is set is that row with it.
proof fn lemma_one_set(
    row: Record,
    set: Seq<(Text, means_as::Term)>,
    keep: Option<means_as::Naming>,
    drop: means_as::Naming,
    name: Text,
    v: Value,
)
    requires
        keep is None,
        drop.names.len() == 0,
        drop.like.len() == 0,
        set.len() == 1,
        set[0].0 == name,
    ensures
        set_on(row, set, keep, drop, seq![v]) == with(row, name, v),
{
    assert(staying(row, keep, drop) == row) by {
        let stays = |c: (Text, Value)|
            !nodes::names_it(drop, c.0) && match keep {
                Some(of) => nodes::names_it(of, c.0),
                None => true,
            };
        assert forall|n: int| 0 <= n < row.len() implies stays(#[trigger] row[n]) by {
            assert(!drop.names.contains(row[n].0));
        }
        lemma_all_stay(row, stays);
    }
    let one = seq![(name, v)];
    assert(Seq::new(set.len(), |k: int| (set[k].0, seq![v][k])) =~= one);
    assert(one.drop_last() =~= Seq::<(Text, Value)>::empty());
    assert(over(row, one.drop_last()) == row);
    assert(over(row, one) == with(row, name, v));
}

/// A table whose rows have the column, as a `search` gives it ([`searched`]).
///
/// [`searched`]: super::meaning::tables::finds::searched
pub(in crate::kql) open spec fn noted(t: Tabled) -> Tabled {
    Tabled {
        columns: tag_first(t.columns, "$table"@),
        may: as_read(t.stored, then(t.may, noted_rows("$table"@))),
        untold: true,
        ..t
    }
}

/// What the walk makes of `search` for a word alone is what the stage promises.
pub(in crate::kql) proof fn lemma_searched_stage(
    k: Kql,
    from: Table,
    to: Table,
    of: Stage,
    exact: bool,
    e: Expr,
    called: Called,
    meets: Predicate,
    kept: Plan,
    set: Seq<(String, Term)>,
)
    requires
        of.is == Does::Search(exact, Some(e), called),
        to == (Table { plan: to.plan, columns: to.columns, ..from }),
        known(to.columns@) == seq![("$table"@, Type::Str)] + known(from.columns@),
        forall|p: means_as::Plan| #[trigger]
            says_plan(kept.formal(), p) ==> (p matches means_as::Plan::Filter { input, condition }
                && says_plan(from.plan.formal(), *input) && says(meets.formal(), condition)),
        is_map(to.plan.formal(), kept.formal(), set),
        set.len() == 1,
        set[0].0@ == "$table"@,
        notes(set[0].1, called),
        text_alone(e) matches Some(s) ==> lone_word(s) ==> word_says(
            k.s.follows().says().rows,
            exact,
            s,
            meets,
        ),
    ensures
        walks_stage(k, from, k, to, of),
{
    let made = to.plan;
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && super::staged::covers_stage(
            q,
            t,
            of,
        ) implies carries(k, from, k, to, q, t, after_stage(q, t, of)) by {
        let s = text_alone(e)->0;
        let found = with_rows(t, then(t.may, alone_rows(q, t, exact, s)));
        let u = noted(found);
        assert(covers_searched(q, t, exact, e, called));
        lemma_no_tag(t.columns, t.open);
        assert(after_stage(q, t, of) == u);
        if stands(k, from, q, t) {
            reveal(gives);
            assert forall|v: World, p: means_as::Plan, at: Scope|
                says_plan(made.formal(), p) && runs(q, v, k.s.named()) && bare(
                    at,
                ) implies #[trigger] gives_so(q, u, v, p, at) by {
                lemma_map_read(made.formal(), kept.formal(), set, p);
                if let means_as::Plan::Map { input, .. } = p {
                    let here = at.part(0);
                    if let means_as::Plan::Filter { input: of, condition } = *input {
                        assert(gives_so(q, t, v, *of, here.part(0)));
                        lemma_kept_here(q, t, exact, e, called, s, meets, v, *input, here);
                        lemma_noted_here(q, found, called, set[0].1, v, p, at);
                    }
                }
            }
        }
    }
}

/// A plain example is covered: `search "word"` over a table of a `string` and a `long`.
proof fn check_a_word_alone_is_covered(q: Asked, t: Tabled, of: Stage, e: Expr)
    requires
        of.is matches Does::Search(false, Some(one), called) && one == e && called is Table,
        e.says matches Says::Literal(lit) && (lit.value matches Some(
            (crate::form::Constant::Text(w), _),
        ) && w@ == "word"@),
        lone_word("word"@),
        number_searched("word"@) is None,
        !q.names.contains("$table"@),
        // The table has these columns, and its rows no other field.
        !t.open,
        t.columns.len() == 2,
        t.columns[0] == ("name"@, Type::Str),
        t.columns[1] == ("count"@, Type::Long),
        forall|rows: Seq<Record>, i: int|
            (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> of_plain(
                #[trigger] on_row(q, t, rows[i]),
            ),
    ensures
        super::staged::covers_stage(q, t, of),
{
    reveal_strlit("has");
    reveal_strlit("word");
    reveal_strlit("==");
    reveal_strlit("$");
    reveal_strlit("name");
    reveal_strlit("count");
    assert("name"@.take(1)[0] == 'n' && "count"@.take(1)[0] == 'c' && "$"@[0] == '$');
    assert(is_ascii_chars("word"@));
    assert(!"word"@.contains(','));
    assert(is_word("has"@, "word"@));
    assert(t.columns[0].1 is Str);
}

} // verus!
