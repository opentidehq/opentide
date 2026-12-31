//! The words Kusto keeps for itself, and the type names it takes, read off
//! the reference parser's verdicts (#1650): a word here is no name unless it
//! is bracketed (`['long']`). Kusto spells them as here: `Long` is a name and
//! no type. Each list is sorted, for a binary search.

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use vstd::prelude::*;

/// The words Kusto refuses as a bare name in an expression: `T | project
/// long`, `T | where where`, `T | extend y = to`. A call (`long(1)`,
/// `time(1)`), an assignment's name (`extend first = 1`) and the operators'
/// own words (`by`, `of`, `to` where the operator takes them) are not read
/// against it.
#[rustfmt::skip]
const IN_EXPRESSIONS: &[&str] = &[
    "__contextual_datatable", "__crossCluster", "__crossDB", "__executeAndCache", "__id",
    "__isFuzzy", "__noWithSource", "__packedColumn", "__projectAway", "__sourceColumnIndex",
    "accumulate", "and", "anomalychart", "areachart", "as", "asc", "bagexpansion", "barchart",
    "between", "boolean", "by", "byte", "cachingpolicy", "callout", "cancel", "card", "char",
    "columnchart", "contains", "contains_cs", "containscs", "cycles", "dataexport", "datascope",
    "datatable", "date", "datetime", "decimal", "decodeblocks", "desc", "double", "dynamic",
    "earliest", "encodingpolicy", "endswith", "endswith_cs", "expandoutput",
    "extent_tags_retention", "external_data", "externaldata", "find", "first", "flags", "float",
    "force_remote", "harddelete", "hardretention", "has", "has_all", "has_any", "has_cs",
    "hasprefix", "hasprefix_cs", "hassuffix", "hassuffix_cs", "hotcache", "in", "int", "int16",
    "int32", "int64", "int8", "invoke", "isfuzzy", "journal", "ladderchart", "last", "latest",
    "like", "likecs", "linechart", "long", "materialize", "mdm", "missing", "nooptimization",
    "notcontains", "notcontainscs", "notlike", "notlikecs", "of", "or", "others", "pathformat",
    "piechart", "pivotchart", "print", "project", "queries", "query_results", "real", "relaxed",
    "restricted_view_access", "row_level_security", "rowstore", "rowstore_references",
    "rowstore_sealinfo", "rowstorepolicy", "rowstores", "sample", "scatterchart", "seal", "seals",
    "search", "set", "shards", "simple", "softdelete", "softretention", "sql", "stackedareachart",
    "startswith", "startswith_cs", "statistics", "storedqueryresultcontainers", "string",
    "tablepurge", "time", "timechart", "timeline", "timepivot", "timespan", "title", "to",
    "toscalar", "totable", "treemap", "uint", "uint16", "uint32", "uint64", "uint8", "ulong",
    "union", "uniqueid", "unrestrictedviewers", "verbose", "viewers", "views", "where",
    "with_itemindex", "with_match_id", "with_step_name", "writeaheadlog",
];

/// The words of [`IN_EXPRESSIONS`] that open a call: the types that convert a
/// value (`long(1)`), and the three the parser reads by themselves.
#[rustfmt::skip]
const CALLED: &[&str] = &[
    "date", "datetime", "decimal", "double", "dynamic", "int", "int32", "int64", "long", "materialize", "real", "time", "timespan", "toscalar", "totable",
];

/// The words of [`IN_EXPRESSIONS`] that an assignment or a declaration may
/// name (`extend title = 1`, `datatable(where: int)`), though no expression
/// can read them back unbracketed.
#[rustfmt::skip]
const DECLARED: &[&str] = &[
    "accumulate", "as", "by", "contains", "datatable", "earliest", "externaldata", "find", "has",
    "in", "invoke", "latest", "materialize", "mdm", "of", "print", "sample", "search", "set",
    "sql", "title", "to", "toscalar", "totable", "verbose", "viewers", "where",
];

/// A bit for the [`slot`] of each word of [`IN_EXPRESSIONS`].
static SLOTS: [u64; 32] = {
    let mut slots = [0; 32];
    let mut i = 0;
    while i < IN_EXPRESSIONS.len() {
        let slot = slot(IN_EXPRESSIONS[i].as_bytes());
        slots[slot >> 6] |= 1 << (slot & 63);
        i += 1;
    }
    slots
};

/// Where [`SLOTS`] keeps a word that is not empty, by its first and last bytes
/// and its length.
const fn slot(word: &[u8]) -> usize {
    let (first, last) = (word[0] as usize, word[word.len() - 1] as usize);
    ((first & 31) << 6 ^ (last & 31) << 1 ^ word.len() << 3 ^ first >> 5) & 2047
}

/// The scalar types a column or parameter declares (`datatable(a: long)`,
/// `(x: string) { … }`, `parse … with a: int`, `parse-kv … as (a: guid)`).
#[rustfmt::skip]
const TYPES: &[&str] = &[
    "bool", "boolean", "date", "datetime", "decimal", "double", "dynamic", "guid", "int", "int64",
    "int8", "long", "real", "string", "time", "timespan", "uniqueid",
];

/// What a `find … project a: type` takes beyond [`TYPES`]: Kusto's parser
/// reads more type names there.
#[rustfmt::skip]
const FIND_TYPES: &[&str] = &[
    "float", "int16", "int32", "uint", "uint16", "uint32", "uint64", "uint8", "ulong",
];

/// Whether `text` is `word`. Trusted: Verus has no contract for the comparison
/// of two `str`s.
// unproved(library): vstd states no equality of two `str`s; stated in full, and
// held by `the_trusted_reads_of_a_text_are_as_stated`
#[inline]
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (text@ == word@))]
pub(super) fn same(text: &str, word: &str) -> bool {
    text == word
}

/// Whether Kusto refuses `word` as a bare name in an expression. Trusted, as
/// each list here: the grammar takes the lists as they are.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::kept(word@))]
pub(super) fn in_expressions(word: &str) -> bool {
    // Most names a query reads share no slot with a word of the list: they skip
    // the search (#2507).
    !word.is_empty() && {
        let slot = slot(word.as_bytes());
        SLOTS[slot >> 6] >> (slot & 63) & 1 == 1 && IN_EXPRESSIONS.binary_search(&word).is_ok()
    }
}

/// Whether a kept `word` opens a call.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::kept_but_called(word@))]
fn called(word: &str) -> bool {
    CALLED.binary_search(&word).is_ok()
}

/// Whether a declaration may name a kept `word`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::kept_but_declared(word@))]
fn declared(word: &str) -> bool {
    DECLARED.binary_search(&word).is_ok()
}

/// Where a bare name stands outside an expression. Which words Kusto refuses
/// there depends on it (#4812); `true` and `false` it refuses in each.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// A table or a member read: `union T`, `a.b`, `search in (T)`.
    Read,
    /// A name an operator or a statement takes as it is: `project-away a`,
    /// `let a = 1`, `as a`.
    Listed,
    /// A name given to a value or a typed column: `extend a = 1`,
    /// `datatable(a: int)`, `scan with (step a: ...)`.
    Declared,
    /// A function that no expression calls: `evaluate f()`, `a.f()`.
    Called,
}

/// Whether `word` is an operator's own option name, which Kusto reads as a
/// column in an expression (`where kind == 1`) and as no other name
/// (`extend kind = 1`).
#[verus_spec(r => ensures r == g::option_word(word@))]
fn is_option(word: &str) -> bool {
    same(word, "kind") || same(word, "with_source") || same(word, "withsource")
}

/// Whether Kusto refuses `word` as a bare name at `place`.
#[verus_spec(r => ensures r == g::refused(place, word@))]
pub(super) fn at(place: Place, word: &str) -> bool {
    match place {
        Place::Read => in_expressions(word),
        Place::Listed => in_expressions(word) || is_option(word),
        Place::Declared => is_option(word) || (in_expressions(word) && !declared(word)),
        Place::Called => {
            in_expressions(word) || is_option(word) || same(word, "bool") || same(word, "guid")
        }
    }
}

/// Whether Kusto refuses `word` as the name of a function that is called:
/// `where(a)`, `T | sort by asc (a)` (#4788). An option's name is a column's,
/// and no function's.
#[verus_spec(r => ensures r == g::uncallable(word@))]
pub(super) fn in_calls(word: &str) -> bool {
    is_option(word) || (in_expressions(word) && !called(word))
}

/// Whether Kusto refuses `word` as the name of a function that returns a
/// table: `where(1) | take 1`, `T | union toscalar()`.
#[verus_spec(r => ensures r == g::table_uncallable(word@))]
pub(super) fn in_table_calls(word: &str) -> bool {
    in_calls(word) || same(word, "dynamic") || same(word, "materialize") || same(word, "toscalar")
}

/// Whether Kusto refuses `word` as a `find … project` column: beyond
/// [`IN_EXPRESSIONS`], the operator's own option names and the booleans
/// (`project kind`, `project true`).
#[verus_spec(r => ensures r == g::find_refused(word@))]
pub(super) fn in_find_project(word: &str) -> bool {
    in_expressions(word)
        || same(word, "false")
        || same(word, "kind")
        || same(word, "pack")
        || same(word, "true")
        || same(word, "with_source")
        || same(word, "withsource")
}

/// Whether `word` names a scalar type where a column or parameter declares
/// one; with `find`, in a `find … project` column.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::scalar_type(word@, find))]
pub(crate) fn is_type(word: &str, find: bool) -> bool {
    TYPES.binary_search(&word).is_ok() || (find && FIND_TYPES.binary_search(&word).is_ok())
}

/// "bracket it" advice for a reserved `word`, as the messages give it.
#[verus_verify(external_body)]
pub(super) fn keyword_message(word: &str) -> String {
    format!("`{word}` is a keyword; to use it as a name, bracket it as ['{word}']")
}

/// What is wrong with a reserved `word` as an option's value, which names no
/// column.
#[verus_verify(external_body)]
pub(super) fn value_message(word: &str) -> String {
    format!("`{word}` is a keyword of KQL and no value of an option")
}

/// What is wrong with a reserved `word` before the star of a pattern: in
/// brackets it is no part of one either.
#[verus_verify(external_body)]
pub(super) fn pattern_message(word: &str) -> String {
    format!("`{word}` is a keyword of KQL and starts no pattern")
}

/// The options whose value names a column, which brackets may hold.
const COLUMN_OPTIONS: &[&str] = &[
    "hint.pass_filters_column",
    "hint.shufflekey",
    "with_component_id",
    "with_itemindex",
    "with_match_id",
    "with_node_id",
    "with_source",
    "with_source_id",
    "with_step_name",
    "with_target_id",
    "withsource",
];

/// Whether the value of the option `name` names a column. It chooses a message
/// here, and the verdict in the analysis.
// unproved(vendor): which options name a column is Kusto's to say; each has a
// case in tests/operator_options.rs
#[verus_verify(external_body)]
pub(crate) fn names_column(name: &str) -> bool {
    COLUMN_OPTIONS.binary_search(&name).is_ok()
}

/// What is wrong with calling a reserved `word`.
#[verus_verify(external_body)]
pub(super) fn called_message(word: &str) -> String {
    format!("`{word}` is a keyword of KQL and no function")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_lists_are_sorted_for_the_binary_search() {
        for list in [
            IN_EXPRESSIONS,
            CALLED,
            DECLARED,
            TYPES,
            FIND_TYPES,
            COLUMN_OPTIONS,
        ] {
            assert!(list.windows(2).all(|w| w[0] < w[1]), "{list:?}");
        }
    }

    #[test]
    fn the_prefilter_keeps_every_reserved_word() {
        for word in IN_EXPRESSIONS {
            assert!(in_expressions(word), "{word}");
        }
        assert!(!in_expressions("") && !in_expressions("l") && !in_expressions("Long"));
    }

    /// The bitmap only spares the search: a slot that stops mixing every byte
    /// it reads keeps the answers and loses the point, so the slots themselves
    /// are held.
    #[test]
    fn a_words_slot_mixes_its_first_and_last_bytes_and_its_length() {
        assert_eq!(slot(b"where"), 1505);
        assert_eq!(slot(b"title"), 1313);
        assert_eq!(slot(b"datatable"), 321);
        assert_eq!(slot(b"Wa"), 1488);
    }

    #[test]
    fn a_keyword_is_no_function_but_a_conversion_is() {
        assert!(CALLED.iter().all(|w| in_expressions(w) && !in_calls(w)));
        for word in ["where", "and", "asc", "in", "string", "first", "kind"] {
            assert!(in_calls(word), "{word}");
        }
        assert!(!in_calls("not") && !in_calls("Where") && !in_calls("count"));
    }

    /// Each place refuses its own words: Kusto 12.4.1's verdicts.
    #[test]
    fn a_word_is_refused_by_where_it_stands() {
        use Place::{Called, Declared, Listed, Read};
        for (word, places) in [
            ("project", &[Read, Listed, Declared, Called][..]),
            ("where", &[Read, Listed, Called]),
            ("kind", &[Listed, Declared, Called]),
            ("guid", &[Called]),
            ("Where", &[]),
            ("count", &[]),
        ] {
            for place in [Read, Listed, Declared, Called] {
                assert_eq!(at(place, word), places.contains(&place), "{word} {place:?}");
            }
        }
        assert!(
            DECLARED
                .iter()
                .all(|w| in_expressions(w) && !at(Declared, w))
        );
    }

    #[test]
    fn kusto_spells_its_keywords_in_lower_case() {
        assert!(in_expressions("long") && !in_expressions("Long"));
        assert!(!in_expressions("kind") && in_find_project("kind"));
        assert!(is_type("uniqueid", false) && !is_type("uniqueidentifier", false));
        assert!(!is_type("float", false) && is_type("float", true));
        assert!(!is_type("Long", true));
    }
}
