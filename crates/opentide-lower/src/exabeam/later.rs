//! The fields that the stages behind a `SELECT` read of the rows that it read: what those
//! rows hand on where the `SELECT` leaves them out.
use opentide_exabeam::reading::{Part, Says};
use opentide_exabeam::statements::{Selected, Shows, Stage, Stages};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::glyphs::same;
use super::names::shows_all;
#[cfg(verus_keep_ghost)]
use super::results;

verus! {

/// Whether a filter names a field.
pub open spec fn part_reads(of: Part, name: Text) -> bool
    decreases of,
{
    match of.says {
        Says::Or(parts) => exists|i: int|
            0 <= i < parts@.len() && part_reads(#[trigger] parts@[i], name),
        Says::And(links) => exists|i: int|
            0 <= i < links@.len() && part_reads((#[trigger] links@[i]).part, name),
        Says::Not(part) => part_reads(*part, name),
        Says::Field(field, ..) | Says::In(field, _) => field@ == name,
        _ => false,
    }
}

/// Whether a column of a `SELECT` names a field: one that it reads, or, beside `*`, where
/// what is there may stay, one that `AS` gives its own name to.
pub open spec fn column_reads(of: Selected, star: bool, name: Text) -> bool {
    ||| star && (of.alias matches Some(alias) && alias@ == name)
    ||| match of.shows {
        Shows::Star => false,
        Shows::Field(field) => field@ == name,
        Shows::Aggregate(_, field) => field matches Some(field) && field@ == name,
        Shows::Extract(field, _) => (field matches Some(field) && field@ == name) || (
        of.alias matches Some(alias) && alias@ == name),
    }
}

/// Whether a stage names a field of the rows before it.
pub open spec fn stage_reads(of: Stage, name: Text) -> bool {
    match of.says {
        Stages::Statement(of) => {
            ||| exists|i: int|
                0 <= i < of.filters@.len() && part_reads(#[trigger] of.filters@[i].0, name)
            ||| of.select matches Some(select) && exists|i: int|
                0 <= i < select.columns@.len() && column_reads(
                    #[trigger] select.columns@[i],
                    results::shows_all(select.columns@),
                    name,
                )
            ||| of.group matches Some((fields, _)) && exists|i: int|
                0 <= i < fields@.len() && (#[trigger] fields@[i])@ == name
            ||| of.order matches Some((fields, _)) && exists|i: int|
                0 <= i < fields@.len() && (#[trigger] fields@[i]).0@ == name
        },
        Stages::Each(each) => each.field matches Some(field) && field@ == name,
        Stages::Unread => false,
    }
}

/// Whether the rows behind a stage have only what it lists, so that no stage behind it
/// can read what the rows before it have.
pub open spec fn cuts_off(of: Stage) -> bool {
    match of.says {
        Stages::Statement(of) => of.select matches Some(select) && !results::shows_all(
            select.columns@,
        ),
        _ => true,
    }
}

/// Whether one of these stages names a field of the rows before the first.
pub open spec fn reads_later(stages: Seq<Stage>, name: Text) -> bool
    decreases stages.len(),
{
    stages.len() > 0 && (stage_reads(stages[0], name) || (!cuts_off(stages[0]) && reads_later(
        stages.skip(1),
        name,
    )))
}

/// Whether one of these names is this one.
pub open spec fn among(of: Seq<String>, name: Text) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i])@ == name
}

/// A name more is among them.
proof fn lemma_among_push(of: Seq<String>, one: String)
    ensures
        forall|name: Text| #[trigger]
            among(of.push(one), name) <==> among(of, name) || one@ == name,
{
    assert forall|name: Text| #[trigger]
        among(of.push(one), name) <==> among(of, name) || one@ == name by {
        if among(of.push(one), name) {
            let i = choose|i: int|
                0 <= i < of.push(one).len() && (#[trigger] of.push(one)[i])@ == name;
            if i < of.len() {
                assert(of[i]@ == name);
            }
        }
        if among(of, name) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i])@ == name;
            assert(of.push(one)[i]@ == name);
        }
        if one@ == name {
            assert(of.push(one)[of.len() as int]@ == name);
        }
    }
}

} // verus!

/// Whether one of these names is this one.
#[verus_spec(r => ensures r == among(of@, name@))]
pub fn listed(of: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] of@[j])@ != name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if same(&of[i], name) {
            return true;
        }
        i += 1;
    }
    false
}

/// Adds a name, where it is not among them yet.
#[verus_spec(
    ensures
        forall|other: Text| #[trigger] among(final(found)@, other) <==> among(old(found)@, other) || other == name@,
)]
fn add(found: &mut Vec<String>, name: &str) {
    if !listed(found, name) {
        let one = name.to_owned();
        proof! { lemma_among_push(found@, one); }
        found.push(one);
    }
}

/// Adds the fields that a filter names.
#[verus_spec(
    ensures
        forall|name: Text| #[trigger] among(final(found)@, name) <==> among(old(found)@, name) || part_reads(*of, name),
    decreases *of,
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn part_names(of: &Part, found: &mut Vec<String>) {
    proof_decl! { let ghost start = found@; }
    match &of.says {
        Says::Or(parts) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= parts@.len(),
                    forall|name: Text| #[trigger] among(found@, name) <==> among(start, name)
                        || exists|j: int| 0 <= j < i && part_reads(#[trigger] parts@[j], name),
                decreases parts@.len() - i,
            ))]
            while i < parts.len() {
                part_names(&parts[i], found);
                i += 1;
            }
        }
        Says::And(links) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= links@.len(),
                    forall|name: Text| #[trigger] among(found@, name) <==> among(start, name)
                        || exists|j: int| 0 <= j < i && part_reads((#[trigger] links@[j]).part, name),
                decreases links@.len() - i,
            ))]
            while i < links.len() {
                part_names(&links[i].part, found);
                i += 1;
            }
        }
        Says::Not(part) => part_names(part, found),
        Says::Field(field, ..) | Says::In(field, _) => add(found, field),
        _ => {}
    }
}

/// Adds the fields that a column of a `SELECT` names.
#[verus_spec(
    ensures
        forall|name: Text| #[trigger] among(final(found)@, name) <==> among(old(found)@, name) || column_reads(*of, star, name),
)]
fn column_names(of: &Selected, star: bool, found: &mut Vec<String>) {
    match &of.shows {
        Shows::Star | Shows::Aggregate(_, None) => {}
        Shows::Field(field) | Shows::Aggregate(_, Some(field)) => add(found, field),
        Shows::Extract(field, _) => {
            if let Some(field) = field {
                add(found, field);
            }
        }
    }
    match &of.alias {
        Some(alias) if star || matches!(of.shows, Shows::Extract(..)) => add(found, alias),
        _ => {}
    }
}

/// Adds the fields that a stage names of the rows before it.
#[verus_spec(
    ensures
        forall|name: Text| #[trigger] among(final(found)@, name) <==> among(old(found)@, name) || stage_reads(*of, name),
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn stage_names(of: &Stage, found: &mut Vec<String>) {
    proof_decl! { let ghost start = found@; }
    match &of.says {
        Stages::Statement(of) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of.filters@.len(),
                    forall|name: Text| #[trigger] among(found@, name) <==> among(start, name)
                        || exists|j: int| 0 <= j < i && part_reads(#[trigger] of.filters@[j].0, name),
                decreases of.filters@.len() - i,
            ))]
            while i < of.filters.len() {
                part_names(&of.filters[i].0, found);
                i += 1;
            }
            proof_decl! { let ghost filtered = found@; }
            if let Some(select) = &of.select {
                let star = shows_all(&select.columns);
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= select.columns@.len(),
                        forall|name: Text| #[trigger] among(found@, name) <==> among(filtered, name)
                            || exists|j: int| 0 <= j < i && column_reads(#[trigger] select.columns@[j], star, name),
                    decreases select.columns@.len() - i,
                ))]
                while i < select.columns.len() {
                    column_names(&select.columns[i], star, found);
                    i += 1;
                }
            }
            proof_decl! { let ghost chosen = found@; }
            if let Some((fields, _)) = &of.group {
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= fields@.len(),
                        forall|name: Text| #[trigger] among(found@, name) <==> among(chosen, name)
                            || exists|j: int| 0 <= j < i && (#[trigger] fields@[j])@ == name,
                    decreases fields@.len() - i,
                ))]
                while i < fields.len() {
                    add(found, &fields[i]);
                    i += 1;
                }
            }
            proof_decl! { let ghost grouped = found@; }
            if let Some((fields, _)) = &of.order {
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= fields@.len(),
                        forall|name: Text| #[trigger] among(found@, name) <==> among(grouped, name)
                            || exists|j: int| 0 <= j < i && (#[trigger] fields@[j]).0@ == name,
                    decreases fields@.len() - i,
                ))]
                while i < fields.len() {
                    add(found, &fields[i].0);
                    i += 1;
                }
            }
        }
        Stages::Each(each) => {
            if let Some(field) = &each.field {
                add(found, field);
            }
        }
        Stages::Unread => {}
    }
}

/// Whether no stage behind this one can read what the rows before it have.
#[verus_spec(r => ensures r == cuts_off(*of))]
fn stops(of: &Stage) -> bool {
    match &of.says {
        Stages::Statement(of) => match &of.select {
            Some(select) => !shows_all(&select.columns),
            None => false,
        },
        _ => true,
    }
}

/// The fields that the stages name of the rows before the first, each once.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] among(r@, name) <==> reads_later(stages@, name),
)]
pub fn read_later(stages: &[Stage]) -> Vec<String> {
    let mut found = Vec::new();
    let mut i = 0;
    proof! { assert(stages@.skip(0) =~= stages@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stages@.len(),
            forall|name: Text| #[trigger] reads_later(stages@, name) <==> among(found@, name) || reads_later(stages@.skip(i as int), name),
        decreases stages@.len() - i,
    ))]
    while i < stages.len() {
        proof! {
            assert(stages@.skip(i as int)[0] == stages@[i as int]);
            assert(stages@.skip(i as int).skip(1) =~= stages@.skip(i + 1));
        }
        stage_names(&stages[i], &mut found);
        if stops(&stages[i]) {
            return found;
        }
        i += 1;
    }
    found
}

#[cfg(test)]
mod tests {
    use opentide_exabeam::ast::SourceFile;
    use opentide_exabeam::statements::stages;
    use opentide_exabeam::syntax_tree;
    use opentide_parse::ast::AstNode;

    use super::read_later;

    /// The names that the stages behind the first of a query read.
    fn read(query: &str) -> Vec<String> {
        let file = SourceFile::cast(syntax_tree(query).unwrap()).unwrap();
        let all = stages(&file.queries().collect::<Vec<_>>());
        read_later(&all[1..])
    }

    #[test]
    fn a_later_filter_reads_each_field_that_it_names_once() {
        let query =
            r#"SELECT user | WHERE NOT host:"a" AND (port:1 OR host:"b" OR dest IN "t"."c")"#;
        assert_eq!(read(query), ["host", "port", "dest"]);
    }

    #[test]
    fn a_later_statement_reads_what_its_clauses_name() {
        assert_eq!(read("SELECT user | SELECT host"), ["host"]);
        assert_eq!(
            read("SELECT user | SELECT *, COUNT(port) GROUP-BY host ORDER-BY dest"),
            ["port", "host", "dest"]
        );
        assert_eq!(
            read(r#"SELECT user | FOREACH host [ SELECT port ] LIMIT 1"#),
            ["host"]
        );
    }

    /// What has only the columns that it lists has nothing more for the stages behind.
    #[test]
    fn nothing_is_read_behind_a_select_without_a_star() {
        assert_eq!(
            read(r#"SELECT user | SELECT host | WHERE port:1"#),
            ["host"]
        );
        assert_eq!(
            read(r#"SELECT user | SELECT *, host | WHERE port:1"#),
            ["host", "port"]
        );
        assert_eq!(
            read(r#"SELECT user | WHERE port:1 | SELECT host"#),
            ["port", "host"]
        );
    }
}
