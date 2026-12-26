//! The rules that operators share: lists and their items, names, column
//! patterns, options, sort keys, typed columns and sub-queries.
//!
//! Ranks at one position, above the expressions': an assignment 23, one or
//! an expression (24, 0), what an item reads 25, an item 26, a list 27. A
//! table of nodes holds a source, so its item is 40 and its own rule 39. A
//! rule between an item and one or an expression takes (24, 1).

use super::*;
use crate::parser::tabular::{Item, Values};

verus! {

// ---- Lists
/// Where an item stands among the rules that read no token between them.
pub open spec fn item_rank(of: Item) -> nat {
    if of is NodeTable {
        40
    } else {
        26
    }
}

/// One item of a list of `of`.
#[verifier::opaque]
pub open spec fn item(t: Seq<Tok>, i: int, of: Item) -> Option<int>
    decreases left(t, i), item_rank(of),
{
    match of {
        Item::AssignmentOrExpr => assignment_or_expr(t, i),
        Item::Assignment => assignment(t, i),
        Item::DeclaredName => declared_name(t, i),
        Item::Expr => expr(t, i),
        Item::Distinct => distinct_item(t, i),
        Item::ColumnRef => column_ref(t, i),
        Item::Reorder => reorder_item(t, i),
        Item::Rename => rename_item(t, i),
        Item::Sort => sort_item(t, i),
        Item::TopNested => top_nested_clause(t, i),
        Item::UnionLeg => union_leg(t, i),
        Item::MvExpand => mv_expand_item(t, i),
        Item::MvApply => mv_apply_item(t, i),
        Item::SeriesAggregate => series_aggregate(t, i),
        Item::Ident => ident(t, i),
        Item::Parameter => parameter(t, i),
        Item::SearchTable => search_table(t, i),
        Item::FindColumn => find_column(t, i),
        Item::NodeTable => make_graph_node_table(t, i),
        Item::GraphToTable => graph_to_table_item(t, i),
        Item::DatatableValue => literal(t, i),
    }
}

/// `item ("," item)*`.
#[verifier::opaque]
pub open spec fn items(t: Seq<Tok>, i: int, of: Item) -> Option<int>
    decreases left(t, i), item_rank(of) + 1,
{
    match item(t, i, of) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            items(t, e + 1, of)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `item ("," item)* ","?`, the last `,` before `close`.
#[verifier::opaque]
pub open spec fn items_until(t: Seq<Tok>, i: int, close: K, of: Item) -> Option<int>
    decreases left(t, i), item_rank(of) + 1,
{
    match item(t, i, of) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            if on(t, e + 1, close) {
                Some(e + 1)
            } else {
                items_until(t, e + 1, close, of)
            }
        } else {
            Some(e)
        },
        None => None,
    }
}

// ---- Names and assignments
/// A name, bracketed or not.
pub open spec fn name_ref(t: Seq<Tok>, i: int) -> Option<int> {
    if any_name(t, i) {
        Some(past_name(t, i))
    } else {
        None
    }
}

/// The name an assignment gives.
pub open spec fn declared_name(t: Seq<Tok>, i: int) -> Option<int> {
    if named(t, i, Place::Declared) {
        Some(past_name(t, i))
    } else {
        None
    }
}

/// `(NAME | "(" NAME ("," NAME)* ")") "=" expr`.
#[verifier::opaque]
pub open spec fn assignment(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 23nat,
{
    let target = if on(t, i, K::L_PAREN) {
        then(t, items(t, i + 1, Item::DeclaredName), K::R_PAREN)
    } else {
        declared_name(t, i)
    };
    match then(t, target, K::EQ) {
        Some(e) => if ahead(t, i, e) {
            expr(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `assignment | expr`: a name or a group that `=` follows is assigned to.
#[verifier::opaque]
pub open spec fn assignment_or_expr(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 24nat, 0nat,
{
    if any_name(t, i) && on(t, past_name(t, i), K::EQ) || on(t, i, K::L_PAREN) && on(
        t,
        after_group(t, i),
        K::EQ,
    ) {
        assignment(t, i)
    } else {
        expr(t, i)
    }
}

// ---- Column patterns
/// Whether the number `text` may be part of a pattern: its digits, or a
/// hexadecimal one (`0x1e3`), and no `1.5` or `1e3`.
pub open spec fn whole(text: Seq<char>) -> bool {
    text.len() > 1 && (text[1] == 'x' || text[1] == 'X') || forall|j: int|
        0 <= j < text.len() ==> '0' <= #[trigger] text[j] <= '9'
}

/// Whether the word at `i`, which may start a pattern, is one Kusto refuses: a
/// word before its star as one an assignment gives (`where*` is a pattern, and
/// `kind*`, `long*` and `true*` are none), and a word alone as `place` has it.
pub open spec fn pattern_refused(t: Seq<Tok>, i: int, place: Place) -> bool {
    reserved(
        t,
        i,
        if on(t, i + 1, K::STAR) && touching(t, i) {
            Place::Declared
        } else {
            place
        },
    )
}

/// Whether token `i` can go on with a pattern: a star, a whole number, or a
/// word that an assignment may give (`*Id`, not `*long`).
pub open spec fn gluable(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::NUMBER) && whole(text(t, i)) || on(t, i, K::STAR) || name(t, i) && !reserved(
        t,
        i,
        Place::Declared,
    )
}

/// Where a run of words, numbers and stars that has reached `end` ends: it
/// goes on over each part that touches the one before it.
pub open spec fn glued(t: Seq<Tok>, end: int) -> int
    decreases left(t, end),
{
    if gluable(t, end) && touching(t, end - 1) {
        glued(t, end + 1)
    } else {
        end
    }
}

/// `column_ref: NAME | pattern`: a bracketed name, or a run that a word or a
/// star starts. A single word is a name, and a run with a star a pattern.
pub open spec fn column_ref(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::QUOTED_IDENT) || open_name(t, i) {
        Some(past_name(t, i))
    } else if name(t, i) || on(t, i, K::STAR) {
        if pattern_refused(t, i, Place::Listed) {
            None
        } else {
            Some(glued(t, i + 1))
        }
    } else {
        None
    }
}

/// `column_ref ("asc" | "desc" | "granny-asc" | "granny-desc")?`.
pub open spec fn reorder_item(t: Seq<Tok>, i: int) -> Option<int> {
    match column_ref(t, i) {
        Some(e) => if on(t, e, K::ASC_KW) || on(t, e, K::DESC_KW) || on(t, e, K::GRANNY_ASC_KW)
            || on(t, e, K::GRANNY_DESC_KW) {
            Some(e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `rename_item: NAME "=" NAME`, the new name first.
pub open spec fn rename_item(t: Seq<Tok>, i: int) -> Option<int> {
    match then(t, declared_name(t, i), K::EQ) {
        Some(e) => if !on(t, e, K::BOOLEAN) && reserved(t, e, Place::Read) {
            None
        } else {
            name_ref(t, e)
        },
        None => None,
    }
}

// ---- Sort keys
/// `("nulls" ("first" | "last"))?`.
pub open spec fn nulls(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::NULLS_KW) {
        if on(t, i + 1, K::FIRST_KW) || on(t, i + 1, K::LAST_KW) {
            Some(i + 2)
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// `sort_item: expr ("asc" | "desc")? nulls`.
#[verifier::opaque]
pub open spec fn sort_item(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    match expr(t, i) {
        Some(e) => nulls(
            t,
            if on(t, e, K::ASC_KW) || on(t, e, K::DESC_KW) {
                e + 1
            } else {
                e
            },
        ),
        None => None,
    }
}

// ---- A word of the operator's own
/// Whether a word of `own` stands where an item starts, and is no name there:
/// `mv-expand limit`, `make-series on = count()`.
pub open spec fn own_word_refused(t: Seq<Tok>, i: int, own: Seq<K>) -> bool {
    (exists|j: int| 0 <= j < own.len() && on(t, i, #[trigger] own[j])) && (on(t, i + 1, K::EQ)
        || !kept(text(t, i)))
}

/// A column of `facet`: a name, not `with`.
pub open spec fn ident(t: Seq<Tok>, i: int) -> Option<int> {
    if own_word_refused(t, i, seq![K::WITH_KW]) || !named(t, i, Place::Read) {
        None
    } else {
        Some(past_name(t, i))
    }
}

// ---- Options
/// Whether the option's value at `i` is one that Kusto refuses there: a word,
/// where `values` says which it takes and `kind` whether the option is a
/// `kind`, or the sign or the timespan of a property. `true` and `false` are
/// values anywhere.
pub open spec fn value_refused(t: Seq<Tok>, i: int, kind: bool, values: Values) -> bool {
    !on(t, i, K::BOOLEAN) && match values {
        Values::Free => reserved(t, i, Place::Listed),
        Values::Parse => reserved(t, i, Place::Listed) && !(kind && (text(t, i) == "relaxed"@
            || text(t, i) == "simple"@)),
        Values::Property => reserved(t, i, Place::Declared) || on(t, i, K::MINUS) || on(
            t,
            i,
            K::PLUS,
        ) || on(t, i, K::TIMESPAN),
        Values::Checked => false,
    }
}

/// The `hint.*` names Kusto's parser knows, spelt as it spells them: it
/// matches case-sensitively, so `hint.Strategy` is no hint either.
pub open spec fn hint(word: Seq<char>) -> bool {
    word == "hint.concurrency"@ || word == "hint.distribution"@ || word == "hint.materialized"@
        || word == "hint.num_partitions"@ || word == "hint.pass_filters"@ || word
        == "hint.pass_filters_column"@ || word == "hint.progressive_top"@ || word == "hint.remote"@
        || word == "hint.shufflekey"@ || word == "hint.spread"@ || word == "hint.strategy"@
}

/// Whether `word` is one of `names`.
pub open spec fn among(names: Seq<&str>, word: Seq<char>) -> bool {
    exists|j: int| 0 <= j < names.len() && (#[trigger] names[j])@ == word
}

/// `"-"? NUMBER | "-"? TIMESPAN | BOOLEAN | STRING+ | NAME`: an option's
/// value, a sign only where it touches its number, and the name bracketed or
/// not. A bracketed name is a column's; an option that names none
/// (`kind=['inner']`) is for the analysis to refuse, as Kusto does.
pub open spec fn option_value(t: Seq<Tok>, i: int) -> Option<int> {
    if (on(t, i, K::MINUS) || on(t, i, K::PLUS)) && (on(t, i + 1, K::NUMBER) || on(
        t,
        i + 1,
        K::TIMESPAN,
    )) && touching(t, i) {
        Some(i + 2)
    } else if on(t, i, K::BOOLEAN) || on(t, i, K::NUMBER) || on(t, i, K::TIMESPAN) {
        Some(i + 1)
    } else if on(t, i, K::STRING) {
        Some(strings(t, i))
    } else {
        name_ref(t, i)
    }
}

/// `option: NAME "=" value`, from its name, whatever that is.
pub open spec fn option_after_name(t: Seq<Tok>, i: int, values: Values) -> Option<int> {
    if !on(t, i + 1, K::EQ) || value_refused(t, i + 2, text(t, i) == "kind"@, values) {
        None
    } else {
        option_value(t, i + 2)
    }
}

/// Whether `name = value` starts at `i`, the name a word or a hint.
pub open spec fn at_option(t: Seq<Tok>, i: int) -> bool {
    (name(t, i) || on(t, i, K::HINT_NAME)) && on(t, i + 1, K::EQ)
}

/// `option*`: any name, of the hints those Kusto knows. `values` says which
/// words they take.
#[verifier::opaque]
pub open spec fn options(t: Seq<Tok>, i: int, values: Values) -> Option<int>
    decreases left(t, i),
{
    if !at_option(t, i) {
        Some(i)
    } else if on(t, i, K::HINT_NAME) && !hint(text(t, i)) {
        None
    } else {
        match option_after_name(t, i, values) {
            Some(e) => if ahead(t, i, e) {
                options(t, e, values)
            } else {
                None
            },
            None => None,
        }
    }
}

/// Whether `hint.name = value` starts at `i`, the name one Kusto knows.
pub open spec fn known_hint(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::HINT_NAME) && on(t, i + 1, K::EQ) && hint(text(t, i))
}

/// `hint_option*`: any other is left to what follows.
#[verifier::opaque]
pub open spec fn hint_options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !known_hint(t, i) {
        Some(i)
    } else {
        match option_after_name(t, i, Values::Free) {
            Some(e) => if ahead(t, i, e) {
                hint_options(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// Whether an option of `mv-expand` starts at `i`: its names are words of the
/// language there, and `kind` without its `=` is a column.
pub open spec fn mv_option_starts(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::KIND_KW) && on(t, i + 1, K::EQ) || on(t, i, K::BAGEXPANSION_KW) || on(
        t,
        i,
        K::WITH_ITEMINDEX_KW,
    ) || on(t, i, K::HINT_NAME)
}

/// `mv_option*`, of the hints those Kusto knows.
#[verifier::opaque]
pub open spec fn mv_options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !mv_option_starts(t, i) {
        Some(i)
    } else if on(t, i, K::HINT_NAME) && !hint(text(t, i)) {
        None
    } else {
        match option_after_name(t, i, Values::Free) {
            Some(e) => if ahead(t, i, e) {
                mv_options(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// Whether `name = value` starts at `i` with one of `names`, spelt exactly.
pub open spec fn named_option(t: Seq<Tok>, i: int, names: Seq<&str>) -> bool {
    name(t, i) && on(t, i + 1, K::EQ) && among(names, text(t, i))
}

/// `option*`, each of `names`: any other is left to what follows.
#[verifier::opaque]
pub open spec fn named_options(t: Seq<Tok>, i: int, names: Seq<&str>) -> Option<int>
    decreases left(t, i),
{
    if !named_option(t, i, names) {
        Some(i)
    } else {
        match option_after_name(t, i, Values::Free) {
            Some(e) => if ahead(t, i, e) {
                named_options(t, e, names)
            } else {
                None
            },
            None => None,
        }
    }
}

/// Whether an option of the `with` list of `externaldata` starts at `i`: its
/// name any that an assignment may give.
pub open spec fn property(t: Seq<Tok>, i: int) -> bool {
    name(t, i) && on(t, i + 1, K::EQ) && !reserved(t, i, Place::Declared)
}

/// `option ("," option)*`, of `names`, or any [`property`] where there is none.
#[verifier::opaque]
pub open spec fn option_list(t: Seq<Tok>, i: int, names: Seq<&str>) -> Option<int>
    decreases left(t, i),
{
    let any = names.len() == 0;
    if any && property(t, i) || !any && named_option(t, i, names) {
        match option_after_name(
            t,
            i,
            if any {
                Values::Property
            } else {
                Values::Free
            },
        ) {
            Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
                option_list(t, e + 1, names)
            } else {
                Some(e)
            },
            None => None,
        }
    } else {
        None
    }
}

/// `("with" "(" option_list? ")")?`.
pub open spec fn with_options(t: Seq<Tok>, i: int, names: Seq<&str>) -> Option<int> {
    if !on(t, i, K::WITH_KW) {
        Some(i)
    } else if !on(t, i + 1, K::L_PAREN) {
        None
    } else if on(t, i + 2, K::R_PAREN) {
        Some(i + 3)
    } else {
        then(t, option_list(t, i + 2, names), K::R_PAREN)
    }
}

// ---- Typed columns
/// `column ("," column)* ","?`, the last `,` before the `)`.
#[verifier::opaque]
pub open spec fn column_types(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    match column(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            if on(t, e + 1, K::R_PAREN) {
                Some(e + 1)
            } else {
                column_types(t, e + 1)
            }
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `"(" column_types? ")"`.
pub open spec fn typed_columns(t: Seq<Tok>, i: int) -> Option<int> {
    if !on(t, i, K::L_PAREN) {
        None
    } else if on(t, i + 1, K::R_PAREN) {
        Some(i + 2)
    } else {
        then(t, column_types(t, i + 1), K::R_PAREN)
    }
}

// ---- Calls and sub-queries
/// Whether `word` is no name of a function that returns a table.
pub open spec fn table_uncallable(word: Seq<char>) -> bool {
    uncallable(word) || word == "dynamic"@ || word == "materialize"@ || word == "toscalar"@
}

/// A call where a table or a list may stand, from its name.
#[verifier::opaque]
pub open spec fn table_call(t: Seq<Tok>, i: int, typeof_: bool) -> Option<int>
    decreases left(t, i), 7nat,
{
    if on(t, i, K::BOOLEAN) || table_uncallable(text(t, i)) {
        None
    } else {
        call(t, i, typeof_)
    }
}

/// `subquery: stage stages`: the operators of `mv-apply`, `fork`, `facet` and
/// `partition`, with no source.
#[verifier::opaque]
pub open spec fn subquery(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 31nat,
{
    match stage(t, i) {
        Some(e) => if ahead(t, i, e) {
            stages(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `"(" subquery ")"`.
#[verifier::opaque]
pub open spec fn paren_subquery(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 32nat,
{
    if on(t, i, K::L_PAREN) {
        then(t, subquery(t, i + 1), K::R_PAREN)
    } else {
        None
    }
}

} // verus!
