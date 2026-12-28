//! What the commands that go row by row, or keep the rows and change their order or
//! columns, give: `search`, `where`, `eval`, `table`, `fields`, `rename`, `fillnull`,
//! `head`, `tail`, `reverse`, `sort`, `dedup`, `convert`, `strcat`, `regex`, `rex`,
//! `erex`, `makemv`, `nomv`, `mvexpand`, `spath`, and those that only change how
//! results are shown ([`shown_only`](super::shown_only)).
//!
//! Each command is a relation between the table before it and the table after it
//! ([`super::command`]). A form of a command that this file does not say is a box:
//! [`boxed`](super::boxed), and [`stops`] holds of it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::{Flow, Searched};
use vstd::prelude::*;

verus! {

// TEMP(spl): said by T5a
/// `search`: at the start, the events it finds, latest first; further down, the rows it
/// keeps.
pub(in crate::spl) uninterp spec fn search_command(
    s: Searched,
    of: plain::Stage,
    search: Option<plain::Search>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `where`: the rows for which its condition is true.
pub(in crate::spl) uninterp spec fn where_command(
    s: Searched,
    of: plain::Stage,
    condition: Option<plain::Expr>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `eval`: each assignment in order.
pub(in crate::spl) uninterp spec fn eval_command(
    s: Searched,
    of: plain::Stage,
    assigned: Option<Vec<plain::Assigned>>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `table`.
pub(in crate::spl) uninterp spec fn table_command(
    s: Searched,
    of: plain::Stage,
    columns: plain::Columns,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `fields`.
pub(in crate::spl) uninterp spec fn fields_command(
    s: Searched,
    of: plain::Stage,
    columns: plain::Columns,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `rename`.
pub(in crate::spl) uninterp spec fn rename_command(
    s: Searched,
    of: plain::Stage,
    renames: Option<Vec<(String, String)>>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `regex`.
pub(in crate::spl) uninterp spec fn regex_command(
    s: Searched,
    of: plain::Stage,
    tested: Option<plain::Tested>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `rex`, `mode=sed` too.
pub(in crate::spl) uninterp spec fn rex_command(
    s: Searched,
    of: plain::Stage,
    pattern: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `erex`.
pub(in crate::spl) uninterp spec fn erex_command(
    s: Searched,
    of: plain::Stage,
    pattern: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `fillnull`.
pub(in crate::spl) uninterp spec fn fillnull_command(
    s: Searched,
    of: plain::Stage,
    names: Option<Vec<String>>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `head`.
pub(in crate::spl) uninterp spec fn head_command(
    s: Searched,
    of: plain::Stage,
    cut: plain::Cut,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `tail`.
pub(in crate::spl) uninterp spec fn tail_command(
    s: Searched,
    of: plain::Stage,
    cut: plain::Cut,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `sort`.
pub(in crate::spl) uninterp spec fn sort_command(
    s: Searched,
    of: plain::Stage,
    sort: plain::Sort,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `dedup`.
pub(in crate::spl) uninterp spec fn dedup_command(
    s: Searched,
    of: plain::Stage,
    dedup: plain::Dedup,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `makemv`.
pub(in crate::spl) uninterp spec fn makemv_command(
    s: Searched,
    of: plain::Stage,
    makemv: plain::Makemv,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `nomv`.
pub(in crate::spl) uninterp spec fn nomv_command(
    s: Searched,
    of: plain::Stage,
    field: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `mvexpand`.
pub(in crate::spl) uninterp spec fn mvexpand_command(
    s: Searched,
    of: plain::Stage,
    field: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `strcat`.
pub(in crate::spl) uninterp spec fn strcat_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `convert`.
pub(in crate::spl) uninterp spec fn convert_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `spath`.
pub(in crate::spl) uninterp spec fn spath_command(
    s: Searched,
    of: plain::Stage,
    path: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// `reverse`.
pub(in crate::spl) uninterp spec fn reverse_command(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// A command that only changes how results are shown or where the search runs
/// ([`shown_only`](super::shown_only)).
pub(in crate::spl) uninterp spec fn shown_command(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5a
/// Whether Splunk may fail the search at one of these commands, where the table before
/// it is `before`: at a form that is a box, and where Splunk refuses it.
pub(in crate::spl) uninterp spec fn stops(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
) -> bool;

} // verus!
