//! `T | search "word"` (#5243): the filter that the lowering makes of a word alone allows what
//! KQL's meaning does ([`super::meaning::tables::finds`]).
//!
//! What is covered is one word as the whole of what is looked for, where nobody reads
//! `$table` ([`tags`]) and the rows have no field but their columns' ([`of_plain`]). The walk
//! gives no column `$table`, so a query that writes that name is not covered.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;
use vstd::utf8::is_ascii_chars;

use super::Kql;
use super::meaning::tables::finds::{alone_at, alone_by, alone_rows, tags, text_alone};
use super::meaning::tables::on_row;
use super::meaning::tables::rows::{
    alike_rows, as_read, picks, read_as, row_by_row, then, with_rows,
};
use super::meaning::texts::{number_searched, star};
use super::meaning::values::asks;
use super::meaning::{Asked, Tabled};
use super::staged::{
    after_stage, after_stages, all_fit, at_work, bare, bare_rows, carries, fits_row, gives,
    gives_so, kept_of, lemma_sifted_rows, runs, sees, stands, walks_stage,
};
use super::starred::{has_texts, is_word, of_plain};
use super::tree::{Argument, Call, Does, Expr, Gives, Item, Says, Set, Stage};
use super::types::{Table, Type};
use crate::form::{Plan, Predicate, Value as _};
use crate::made::{dressed, says, says_plan};
use crate::profile::RowsSay;
use crate::told::exact::{comes_to, heard, lemma_dressed_may, may_be, sifted};
use crate::told::outcomes::just;

verus! {

/// Whether the walk takes a text alone for a word: one that is not empty, of ASCII and with no
/// `*`, as [`super::searched::is_lone_word`] answers.
pub(in crate::kql) uninterp spec fn lone_word(s: Text) -> bool;

/// Whether the proof covers a `search` for this, over the rows of a table: a word alone, a
/// table with a column of texts, and each row that may come has no field but its columns'.
pub(in crate::kql) open spec fn covers_searched(q: Asked, t: Tabled, exact: bool, e: Expr) -> bool {
    &&& !tags(q)
    &&& has_texts(t.columns)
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

/// Whether a stage gives the same rows, but for that column, of a table whose `$table` is left
/// out ([`Tabled::untold`]): it reads each column by its name.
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
        | Does::As(..) => true,
        _ => false,
    }
}

/// Whether each stage has every column before it that Kusto looks in: where a `search` before it
/// left `$table` out, it looks by name. Measured (Kusto emulator, 2027-01-01): `T | search "q" |
/// search "search_arg0"` gives the rows, and `union T, T | search "q" | distinct *` one for each table.
pub(in crate::kql) open spec fn sees_all(q: Asked, from: Tabled, stages: Seq<Stage>) -> bool {
    forall|i: int|
        0 <= i < stages.len() && after_stages(q, from, stages, i as nat).untold ==> looks_by_name(
            #[trigger] stages[i],
        )
}

/// A second `search` is not covered after one that left `$table` out.
proof fn check_a_second_search_is_left_out(q: Asked, from: Tabled, stages: Seq<Stage>)
    requires
        stages.len() == 2,
        stages[0].is is Search && stages[1].is is Search,
        !tags(q),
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
        q.rows == rows && #[trigger] asks(q, w, at) && of_plain(q) && is_word(alone_by(exact), s)
            ==> may_be(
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
        q.rows == rows && #[trigger] asks(q, w, at) && of_plain(q) && is_word(
            alone_by(exact),
            s,
        ) implies may_be(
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
    s: Text,
    meets: Predicate,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        covers_searched(q, t, exact, e),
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
        gives_so(
            q,
            with_rows(t, as_read(t.stored, then(t.may, alone_rows(q, t, exact, s)))),
            w,
            p,
            at,
        ),
{
    let found = then(t.may, alone_rows(q, t, exact, s));
    let after = with_rows(t, as_read(t.stored, found));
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
                lemma_read_itself(t.stored, found, g);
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
                lemma_read_itself(t.stored, found, f);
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

/// What the walk makes of `search` for a word alone is what the stage promises.
pub(in crate::kql) proof fn lemma_searched_stage(
    k: Kql,
    from: Table,
    to: Table,
    of: Stage,
    exact: bool,
    e: Expr,
    meets: Predicate,
    made: Plan,
)
    requires
        of.is == Does::Search(exact, Some(e)),
        to == (Table { plan: made, ..from }),
        forall|p: means_as::Plan| #[trigger]
            says_plan(made.formal(), p) ==> (p matches means_as::Plan::Filter { input, condition }
                && says_plan(from.plan.formal(), *input) && says(meets.formal(), condition)),
        text_alone(e) matches Some(s) ==> lone_word(s) ==> word_says(
            k.s.follows().says().rows,
            exact,
            s,
            meets,
        ),
    ensures
        walks_stage(k, from, k, to, of),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && super::staged::covers_stage(
            q,
            t,
            of,
        ) implies carries(k, from, k, to, q, t, after_stage(q, t, of)) by {
        let s = text_alone(e)->0;
        let u = with_rows(t, as_read(t.stored, then(t.may, alone_rows(q, t, exact, s))));
        let u = Tabled { untold: true, ..u };
        assert(covers_searched(q, t, exact, e));
        assert(after_stage(q, t, of) == u);
        if stands(k, from, q, t) {
            reveal(gives);
            assert forall|v: World, p: means_as::Plan, at: Scope|
                says_plan(made.formal(), p) && runs(q, v, k.s.named()) && bare(
                    at,
                ) implies #[trigger] gives_so(q, u, v, p, at) by {
                if let means_as::Plan::Filter { input, condition } = p {
                    assert(gives_so(q, t, v, *input, at.part(0)));
                    lemma_kept_here(q, t, exact, e, s, meets, v, p, at);
                }
            }
        }
    }
}

/// A plain example is covered: `search "word"` over a table of a `string` and a `long`.
proof fn check_a_word_alone_is_covered(q: Asked, t: Tabled, of: Stage, e: Expr)
    requires
        of.is == Does::Search(false, Some(e)),
        e.says matches Says::Literal(lit) && (lit.value matches Some(
            (crate::form::Constant::Text(w), _),
        ) && w@ == "word"@),
        lone_word("word"@),
        number_searched("word"@) is None,
        !q.names.contains("$table"@),
        // The table has these columns, and its rows no other field.
        !t.open,
        t.columns.len() == 2,
        t.columns[0].1 == Type::Str,
        t.columns[1].1 == Type::Long,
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
    assert(is_ascii_chars("word"@));
    assert(!"word"@.contains(','));
    assert(is_word("has"@, "word"@));
    assert(t.columns[0].1 is Str);
}

} // verus!
