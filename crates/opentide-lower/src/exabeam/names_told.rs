//! What `names` needs of the definitions in `results`: each taken one column further,
//! and what they read of what is known.
use opentide_exabeam::statements::{Function, Selected, Shows, Statement};
use vstd::prelude::*;

use super::column::{Holds, Shown, names_of};
use super::given::{known_by, knows};
use super::meaning::{Asked, Named, field_of, field_of_event, last_named, lower};
use super::results::{self, Known, asked_names};

verus! {

/// What the names of the lowering are asked of.
pub open spec fn asked_of(shown: Shown) -> Asked {
    asked_names(known_by(shown, None, None))
}

/// Whatever is known of these names asks the same of them.
pub proof fn lemma_asked(shown: Shown)
    ensures
        knows(shown, known_by(shown, None, None)),
        forall|k: Known| #[trigger] knows(shown, k) ==> asked_names(k) == asked_of(shown),
{
}

/// A name has a last column where some column has it.
pub proof fn lemma_named_somewhere(shown: Seq<(Seq<char>, Named)>, small: Seq<char>)
    ensures
        last_named(shown, small) is Some <==> exists|i: int|
            0 <= i < shown.len() && (#[trigger] shown[i]).0 == small,
    decreases shown.len(),
{
    if shown.len() > 0 {
        let before = shown.drop_last();
        lemma_named_somewhere(before, small);
        if shown.last().0 == small {
            assert(shown[shown.len() - 1].0 == small);
        } else {
            if exists|i: int| 0 <= i < shown.len() && (#[trigger] shown[i]).0 == small {
                let i = choose|i: int| 0 <= i < shown.len() && (#[trigger] shown[i]).0 == small;
                assert(before[i] == shown[i]);
            }
            if exists|i: int| 0 <= i < before.len() && (#[trigger] before[i]).0 == small {
                let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]).0 == small;
                assert(before[i] == shown[i]);
            }
        }
    }
}

/// One column more adds one to the nameless where it is made and has no `AS`.
pub proof fn lemma_nameless_step(of: Seq<Selected>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        results::nameless(of.take(i + 1)) == results::nameless(of.take(i)) + if results::is_made(
            of[i],
        ) && of[i].alias is None {
            1nat
        } else {
            0
        },
{
    assert(of.take(i + 1).drop_last() =~= of.take(i));
    assert(of.take(i + 1).last() == of[i]);
}

/// One column more adds its name where it is an extraction that has one.
pub proof fn lemma_extracted_step(of: Seq<Selected>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        results::extracted_names(of.take(i + 1)) == match (of[i].shows, of[i].alias) {
            (Shows::Extract(..), Some(alias)) => results::extracted_names(of.take(i)).push(
                (
                    lower(alias@),
                    Named { name: alias@, holds: Holds::Text, unsaid: None, other: None },
                ),
            ),
            _ => results::extracted_names(of.take(i)),
        },
{
    assert(of.take(i + 1).drop_last() =~= of.take(i));
    assert(of.take(i + 1).last() == of[i]);
}

/// The column that a filter may or may not read by a name that `AS` gives.
pub open spec fn early(k: Known, of: Selected) -> (Seq<char>, Named) {
    (lower(of.alias->0@), results::early_name(k, of))
}

/// One column more adds its name where `AS` gives one that the rows do not have, to a
/// column that is no extraction.
pub proof fn lemma_early_step(k: Known, of: Seq<Selected>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        results::early_names(k, of.take(i + 1)) == match (of[i].shows, of[i].alias) {
            (Shows::Extract(..), _) => results::early_names(k, of.take(i)),
            (_, Some(alias)) if last_named(k.shown, lower(alias@)) is None && field_of_event(
                alias@,
            ).holds is Unknown => results::early_names(k, of.take(i)).push(early(k, of[i])),
            _ => results::early_names(k, of.take(i)),
        },
{
    assert(of.take(i + 1).drop_last() =~= of.take(i));
    assert(of.take(i + 1).last() == of[i]);
}

/// The early names depend only on what a query can read of the rows.
pub proof fn lemma_early_shown(k: Known, j: Known, of: Seq<Selected>)
    requires
        k.shown == j.shown,
        k.closed == j.closed,
        k.before == j.before,
    ensures
        results::early_names(k, of) == results::early_names(j, of),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_early_shown(k, j, of.drop_last());
        assert(asked_names(k) == asked_names(j));
        assert(results::early_name(k, of.last()) == results::early_name(j, of.last()));
    }
}

/// What a column of the result holds.
pub open spec fn holds_shown(q: Asked, of: Selected) -> Holds {
    match of.shows {
        Shows::Field(written) => field_of(q, written@).holds,
        Shows::Aggregate(Function::Min | Function::Max, Some(field)) => field_of(q, field@).holds,
        Shows::Aggregate(..) => Holds::Number,
        _ => Holds::Text,
    }
}

/// One column more adds its name where a page gives it one that no column before it has.
pub proof fn lemma_shown_step(q: Asked, of: Seq<Selected>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        results::shown_names(q, of, i + 1) == match results::name_of(q, of, i) {
            Some(name) if last_named(
                results::shown_names(q, of, i),
                lower(name),
            ) is None => results::shown_names(q, of, i).push(
                (
                    lower(name),
                    Named { name, holds: holds_shown(q, of[i]), unsaid: None, other: None },
                ),
            ),
            _ => results::shown_names(q, of, i),
        },
{
}

/// Whether two columns have one name and are not one field.
pub open spec fn clashes(q: Asked, of: Seq<Selected>, i: int, j: int) -> bool {
    results::name_twice(q, of, i, j) && !(results::field_at(q, of[i]) is Some && results::field_at(
        q,
        of[i],
    ) == results::field_at(q, of[j]))
}

/// Whether one column reads the field that another, an extraction, has the name of.
pub open spec fn either(q: Asked, of: Seq<Selected>, i: int, j: int) -> bool {
    of[j].shows is Extract && (of[j].alias matches Some(alias) && results::is_there(q, alias@) && (
    results::field_read(of[i]) matches Some(name) && lower(name) == lower(alias@)))
}

/// Whether a column of a grouping statement is one that it may show.
pub open spec fn plain(q: Asked, fields: Seq<String>, of: Seq<Selected>, i: int) -> bool {
    match of[i].shows {
        Shows::Star => false,
        Shows::Field(written) => results::is_key(q, fields, field_of(q, written@)),
        Shows::Extract(..) => of[i].alias matches Some(alias) && results::is_key(
            q,
            fields,
            field_of(q, alias@),
        ),
        Shows::Aggregate(..) => results::name_of(q, of, i) matches Some(name) ==> !results::is_key(
            q,
            fields,
            Named { name, holds: Holds::Number, unsaid: None, other: None },
        ),
    }
}

/// A grouping statement has a meaning where each column is one that it may show and,
/// with `DISTINCT`, each field of the group is shown.
pub proof fn lemma_plainly(q: Asked, of: Statement, columns: Seq<Selected>)
    ensures
        results::groups_plainly(q, of, columns) <==> {
            &&& forall|i: int|
                0 <= i < columns.len() ==> #[trigger] plain(
                    q,
                    results::group_fields(of),
                    columns,
                    i,
                )
            &&& (of.select matches Some(select) && select.distinct) ==> forall|j: int|
                0 <= j < results::group_fields(of).len() ==> results::shows_key(
                    q,
                    columns,
                    #[trigger] field_of(q, results::group_fields(of)[j]@),
                )
        },
{
    let fields = results::group_fields(of);
    let shown = |i: int|
        match columns[i].shows {
            Shows::Star => false,
            Shows::Field(written) => results::is_key(q, fields, field_of(q, written@)),
            Shows::Extract(..) => columns[i].alias matches Some(alias) && results::is_key(
                q,
                fields,
                field_of(q, alias@),
            ),
            Shows::Aggregate(..) => results::name_of(q, columns, i) matches Some(name) ==> !exists|
                j: int,
            |
                0 <= j < fields.len() && lower((#[trigger] field_of(q, fields[j]@)).name) == lower(
                    name,
                ),
        };
    assert forall|i: int| 0 <= i < columns.len() implies #[trigger] plain(q, fields, columns, i)
        == shown(i) by {
        if let Some(name) = results::name_of(q, columns, i) {
            let of = Named { name, holds: Holds::Number, unsaid: None, other: None };
            if results::is_key(q, fields, of) {
                let j = choose|j: int|
                    0 <= j < fields.len() && lower(#[trigger] field_of(q, fields[j]@).name)
                        == lower(of.name);
                assert(lower(field_of(q, fields[j]@).name) == lower(name));
            }
        }
    }
    if results::groups_plainly(q, of, columns) {
        assert forall|i: int| 0 <= i < columns.len() implies #[trigger] plain(
            q,
            fields,
            columns,
            i,
        ) by {
            let column = columns[i];
            assert(shown(i));
        }
    }
    if forall|i: int| 0 <= i < columns.len() ==> #[trigger] plain(q, fields, columns, i) {
        assert forall|i: int| 0 <= i < columns.len() implies match (#[trigger] columns[i]).shows {
            Shows::Star => false,
            Shows::Field(written) => results::is_key(q, fields, field_of(q, written@)),
            Shows::Extract(..) => columns[i].alias matches Some(alias) && results::is_key(
                q,
                fields,
                field_of(q, alias@),
            ),
            Shows::Aggregate(..) => results::name_of(q, columns, i) matches Some(name) ==> !exists|
                j: int,
            |
                0 <= j < fields.len() && lower((#[trigger] field_of(q, fields[j]@)).name) == lower(
                    name,
                ),
        } by {
            assert(plain(q, fields, columns, i));
            assert(shown(i));
        }
    }
}

} // verus!
