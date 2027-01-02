//! A hunt read into plain data: its source, and its commands in turn with what each
//! says of the names after it.

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StrSliceExecFns;

use super::combine::{join, lookup, named, read_columns, source_text, union};
use super::context::{Collected, Cx, Kind, Scope};
#[cfg(verus_keep_ghost)]
use super::seen_to::read_hunt;
use super::seen_to::seen_to;
use super::{Does, Flag, Gives, Group, Hunt, Piece, Set, Stage, Start, Top, Unread};
use crate::ast;
use crate::reading::{Literal, MOST_LEVELS, Part, Says, field_name, literal, part, spanned, strip};
use crate::syntax::{SyntaxKind as K, SyntaxNode};

#[cfg(verus_keep_ghost)]
verus! {

/// A query's tree, opaque: only `gathered` reads it.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExQuery(ast::Query);

} // verus!
/// The pipelines inside one another that are read: a join's queries, a union's and a
/// subquery's.
const MOST_PIPELINES: u32 = 4;

/// The most queries a `join` or a `union` takes.
pub(super) const MOST_QUERIES: usize = 10;

/// The longest format of `parse` that is read, in bytes.
const FORMAT_MOST: usize = 2000;

/// The most fields one format may name.
const FIELDS_MOST: usize = 32;

/// What a hunt says; `None` where it has neither a filter nor a command.
#[must_use]
#[verus_spec(r => ensures r matches Some(hunt) ==> read_hunt(hunt))]
pub fn read(query: &ast::Query) -> Option<Hunt> {
    match gathered(query) {
        Some(hunt) => {
            if seen_to(&hunt) {
                Some(hunt)
            } else {
                // No hunt that the reader makes comes here.
                let unread = Unread {
                    name: "query",
                    closed: false,
                };
                Some(Hunt {
                    at: hunt.at,
                    start: Start::Unread(unread, hunt.at),
                    stages: Vec::new(),
                    unlimited: hunt.unlimited,
                })
            }
        }
        None => None,
    }
}

/// The hunt as its tree has it.
// unproved(library): it reads a `rowan` tree; `read` checks what it gives
#[verus_verify(external_body)]
fn gathered(query: &ast::Query) -> Option<Hunt> {
    let initial = query.expr();
    let stages: Vec<ast::Stage> = query.stages().collect();
    if initial.is_none() && stages.is_empty() {
        return None;
    }
    let at = spanned(query.syntax());
    Some(pipeline(&mut Cx::hunt(), initial, &stages, at, MOST_LEVELS).hunt)
}

/// A query, and the columns it gives where it names them all.
pub(super) struct Made {
    pub hunt: Hunt,
    pub columns: Option<Vec<String>>,
}

/// A command that is not said: the name of its box.
pub(super) const fn unsupported(name: &'static str) -> Unread {
    Unread {
        name,
        closed: false,
    }
}

/// A command whose effect SentinelOne keeps to itself.
pub(super) const fn closed(name: &'static str) -> Unread {
    Unread { name, closed: true }
}

/// One query, read in a context of its own, which then says what its commands say of
/// its names.
// unproved(library): it reads a `rowan` tree or the catalogue
pub(super) fn pipeline(
    cx: &mut Cx,
    initial: Option<ast::Expr>,
    stages: &[ast::Stage],
    at: ByteSpan,
    levels: u32,
) -> Made {
    let unlimited = initial
        .iter()
        .map(AstNode::syntax)
        .chain(stages.iter().map(AstNode::syntax))
        .flat_map(SyntaxNode::descendants)
        .any(|node| ast::NolimitStage::can_cast(node.kind()));
    if cx.nesting >= MOST_PIPELINES {
        let start = Start::Unread(unsupported("nesting"), at);
        let stages = Vec::new();
        return Made {
            hunt: Hunt {
                at,
                start,
                stages,
                unlimited,
            },
            columns: None,
        };
    }
    // The context is this pipeline's own (`Cx::inner` hands each its copy), so nothing counts
    // the way out of it.
    cx.nesting += 1;
    let mut columns = None;
    let first = stages.first().filter(|stage| {
        initial.is_none()
            && matches!(
                stage,
                ast::Stage::DatasetStage(_)
                    | ast::Stage::DatasourceStage(_)
                    | ast::Stage::JoinStage(_)
                    | ast::Stage::UnionStage(_)
            )
    });
    let (start, rest) = match first {
        Some(first) => {
            let rest = stages.get(1..).unwrap_or_default();
            let start = source(cx, first, rest, &mut columns);
            (start, rest)
        }
        None => {
            let filter = initial.map(|filter| {
                (cx.filter, cx.initial) = (true, true);
                let filter = part(&filter, levels, cx);
                (cx.filter, cx.initial) = (false, false);
                filter
            });
            let within = std::mem::take(&mut cx.within);
            (Start::Events(filter, within), stages)
        }
    };
    let stages = rest.iter().map(|of| stage(cx, of, &mut columns)).collect();
    Made {
        hunt: Hunt {
            at,
            start,
            stages,
            unlimited,
        },
        columns,
    }
}

/// The rows are no longer the events', and nothing is known of their columns.
// unproved(library): it reads a `rowan` tree or the catalogue
fn opaque(cx: &mut Cx, columns: &mut Option<Vec<String>>) {
    cx.scope.new_table(Vec::new());
    cx.scope.capped = true;
    cx.windows = None;
    cx.within.clear();
    *columns = None;
}

/// The command that the rows of a query come from.
// unproved(library): it reads a `rowan` tree or the catalogue
fn source(
    cx: &mut Cx,
    first: &ast::Stage,
    rest: &[ast::Stage],
    columns: &mut Option<Vec<String>>,
) -> Start {
    let at = spanned(first.syntax());
    let made = match first {
        ast::Stage::DatasetStage(of) => {
            let name = of
                .source_name()
                .map(|name| source_text(&name))
                .unwrap_or_default();
            opaque(cx, columns);
            return Start::Table(name, at, read_columns(rest));
        }
        ast::Stage::JoinStage(of) => join(cx, of, at, columns).map(Start::Join),
        ast::Stage::UnionStage(of) => {
            union(cx, of, columns).map(|queries| Start::Union(at, queries))
        }
        _ => Err(closed("datasource")),
    };
    made.unwrap_or_else(|unread| {
        opaque(cx, columns);
        Start::Unread(unread, at)
    })
}

/// A command after the source.
// unproved(library): it reads a `rowan` tree or the catalogue
fn stage(cx: &mut Cx, of: &ast::Stage, columns: &mut Option<Vec<String>>) -> Stage {
    let at = spanned(of.syntax());
    cx.windows = matches!(
        of,
        ast::Stage::FilterStage(_)
            | ast::Stage::ColumnsStage(_)
            | ast::Stage::LetStage(_)
            | ast::Stage::SortStage(_)
    )
    .then(Vec::new);
    let does = command(cx, of, at, columns).unwrap_or_else(|unread| {
        opaque(cx, columns);
        // The command may have made a table, which `== null` is asked of.
        cx.scope.nulls |= matches!(of, ast::Stage::UnknownStage(_));
        Does::Unread(unread)
    });
    let windows = cx.windows.take().unwrap_or_default();
    let within = std::mem::take(&mut cx.within);
    cx.assigned.clear();
    Stage {
        at,
        windows,
        within,
        does,
    }
}

// unproved(library): it reads a `rowan` tree or the catalogue
fn command(
    cx: &mut Cx,
    of: &ast::Stage,
    at: ByteSpan,
    columns: &mut Option<Vec<String>>,
) -> Result<Does, Unread> {
    match of {
        ast::Stage::FilterStage(of) => {
            let expr = of.expr().ok_or(unsupported("filter"))?;
            cx.filter = true;
            let filter = part(&expr, MOST_LEVELS, cx);
            cx.filter = false;
            Ok(Does::Filter(filter))
        }
        ast::Stage::ColumnsStage(of) => columns_stage(cx, of, columns),
        ast::Stage::LetStage(of) => let_stage(cx, of, columns),
        ast::Stage::GroupStage(of) => group(cx, of, columns),
        ast::Stage::TopStage(of) => top(cx, of, columns),
        ast::Stage::SortStage(of) => sort(cx, of),
        ast::Stage::LimitStage(of) => limit(cx, of),
        ast::Stage::NolimitStage(_) => Ok(Does::Unlimited),
        ast::Stage::ParseStage(of) => parse(cx, of, at, columns),
        ast::Stage::LookupStage(of) => lookup(cx, of, at, columns),
        ast::Stage::SavelookupStage(of) => {
            let name = of
                .source_names()
                .next()
                .map(|name| source_text(&name))
                .unwrap_or_default();
            // It returns a row of its own that says what it saved.
            opaque(cx, columns);
            Ok(Does::Save(name))
        }
        ast::Stage::TransposeStage(_) => Err(unsupported("transpose")),
        ast::Stage::CompareStage(_) => Err(unsupported("compare")),
        ast::Stage::DatasetStage(_) => Err(closed("dataset")),
        ast::Stage::JoinStage(_) => Err(closed("join")),
        ast::Stage::UnionStage(_) => Err(closed("union")),
        ast::Stage::DatasourceStage(_) => Err(closed("datasource")),
        ast::Stage::UnknownStage(_) => Err(closed("command")),
    }
}

/// The column an assignment names: its name, else the field or the text it is.
// unproved(library): it reads a `rowan` tree or the catalogue
fn assigned_name(of: &ast::Assignment) -> String {
    if let Some(name) = of.name() {
        return named(&name);
    }
    let Some(value) = of.value() else {
        return String::new();
    };
    if let ast::Expr::Field(field) = &value
        && let Some(name) = field_name(field)
    {
        return name;
    }
    value.syntax().text().to_string()
}

verus! {

/// Whether every name has a character, begins with no `$` and is no other one's.
pub open spec fn names_once(names: Seq<String>) -> bool {
    &&& forall|i: int|
        0 <= i < names.len() ==> (#[trigger] names[i])@.len() > 0 && names[i]@[0] != '$'
    &&& forall|i: int, j: int|
        0 <= i < j < names.len() ==> (#[trigger] names[i])@ != (#[trigger] names[j])@
}

} // verus!

/// Whether every column a command makes has a name, and each a name of its own: none that
/// begins with `$`, as a module's own columns do.
#[verus_spec(r => ensures r == names_once(names@))]
fn named_once(names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|a: int|
                0 <= a < i ==> (#[trigger] names@[a])@.len() > 0 && names@[a]@[0] != '$',
            forall|a: int, b: int|
                0 <= a < b < i ==> (#[trigger] names@[a])@ != (#[trigger] names@[b])@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].is_empty() || names[i].as_str().get_char(0) == '$' {
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < names@.len(),
                forall|a: int| 0 <= a < j ==> (#[trigger] names@[a])@ != names@[i as int]@,
            decreases i - j,
        ))]
        while j < i {
            if names[j] == names[i] {
                proof! { assert(names@[j as int]@ == names@[i as int]@); }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// The assignments that have a value, each read, and what each holds.
// unproved(library): it reads a `rowan` tree or the catalogue
fn sets(
    cx: &mut Cx,
    of: impl Iterator<Item = ast::Assignment>,
    kinds: &mut Vec<(String, Option<Kind>)>,
) -> Vec<Set> {
    let mut made = Vec::new();
    for one in of {
        let name = assigned_name(&one);
        let Some(value) = one.value() else { continue };
        let value = part(&value, MOST_LEVELS, cx);
        kinds.push((name.clone(), cx.kind(&value)));
        made.push(Set { name, value });
    }
    made
}

/// `columns a, b = x`: these columns and no others.
// unproved(library): it reads a `rowan` tree or the catalogue
fn columns_stage(
    cx: &mut Cx,
    of: &ast::ColumnsStage,
    columns: &mut Option<Vec<String>>,
) -> Result<Does, Unread> {
    let names: Vec<String> = of.assignments().map(|a| assigned_name(&a)).collect();
    if !named_once(&names) {
        return Err(unsupported("columns"));
    }
    let mut kinds = Vec::new();
    let set = sets(cx, of.assignments(), &mut kinds);
    cx.scope.new_table(kinds);
    *columns = Some(set.iter().map(|set| set.name.clone()).collect());
    Ok(Does::Columns(set))
}

/// `let a = x`: new columns beside the row's own.
// unproved(library): it reads a `rowan` tree or the catalogue
fn let_stage(
    cx: &mut Cx,
    of: &ast::LetStage,
    columns: &mut Option<Vec<String>>,
) -> Result<Does, Unread> {
    let names: Vec<String> = of.assignments().map(|a| assigned_name(&a)).collect();
    // What assigns nothing would be read and dropped.
    if !named_once(&names) || of.assignments().any(|one| one.value().is_none()) {
        return Err(unsupported("let"));
    }
    let mut set = Vec::new();
    let mut expanded = Vec::new();
    let mut kinds = Vec::new();
    let mut copied = Vec::new();
    for one in of.assignments() {
        let name = assigned_name(&one);
        let Some(value) = one.value().map(strip) else {
            continue;
        };
        let (value_read, kind) = if let Some(array) = cx.array_of(&value, MOST_LEVELS) {
            expanded.push(name.clone());
            (array, None)
        } else {
            let read = part(&value, MOST_LEVELS, cx);
            let kind = cx.kind(&read);
            (read, kind)
        };
        if cx.copies(&value) {
            copied.push(name.clone());
        }
        // Another assignment of this `let` may read it.
        cx.assigned.insert(name.clone(), value_read.clone());
        kinds.push((name.clone(), kind));
        set.push(Set {
            name,
            value: value_read,
        });
    }
    // No page says whether the elements of two stand side by side, or each with each.
    if expanded.len() > 1 {
        return Err(unsupported("expand"));
    }
    // What another command made is no field that this `let` creates.
    let created = names
        .into_iter()
        .filter(|name| {
            let absent = columns.as_ref().is_some_and(|all| !all.contains(name));
            absent || cx.scope.raw(name) || cx.scope.by_let.contains(name)
        })
        .collect::<Vec<String>>();
    for (name, kind) in kinds {
        if let Some(columns) = columns
            && !columns.contains(&name)
        {
            columns.push(name.clone());
        }
        cx.scope.defines(&name, kind);
    }
    cx.scope.copied.extend(copied);
    cx.scope.by_let.extend(created);
    Ok(Does::Let(set, expanded))
}

/// `group a, b by c, d`.
// unproved(library): it reads a `rowan` tree or the catalogue
fn group(
    cx: &mut Cx,
    of: &ast::GroupStage,
    columns: &mut Option<Vec<String>>,
) -> Result<Does, Unread> {
    let mut kinds = Vec::new();
    let keys = of.by_clause().into_iter().flat_map(|by| by.assignments());
    let by = sets(cx, keys, &mut kinds);
    let mut names: Vec<String> = by.iter().map(|set| set.name.clone()).collect();
    // The assignments read the new table, and the aggregates in them the one before it: a key
    // `timestamp` is a column beside them, and the event's time inside of them.
    let mut table = Scope::default();
    table.new_table(kinds.clone());
    table.nulls = cx.scope.nulls;
    table.capped = true;
    cx.group = Some(Collected {
        before: Some(std::mem::replace(&mut cx.scope, table)),
        ..Collected::default()
    });
    let mut after = Vec::new();
    for one in of.assignments() {
        let name = assigned_name(&one);
        let Some(value) = one.value().map(strip) else {
            continue;
        };
        names.push(name.clone());
        if let Some(group) = &mut cx.group {
            let whole = matches!(value, ast::Expr::Call(_) | ast::Expr::MethodCall(_));
            group.direct = whole.then(|| (spanned(value.syntax()), name.clone()));
        }
        let value = part(&value, MOST_LEVELS, cx);
        kinds.push((name.clone(), cx.kind(&value)));
        // A column of its own name may also be one that a command before made.
        let aggs = cx.group.as_ref().map_or(&[][..], |group| &group.aggs);
        let made = aggs.iter().any(|agg| agg.column == name);
        if !(made && matches!(&value.says, Says::Column(column, _) if *column == name)) {
            after.push(Set { name, value });
        }
    }
    let mut collected = cx.group.take().unwrap_or_default();
    if let Some(before) = collected.before.take() {
        cx.scope = before;
    }
    if !named_once(&names) {
        return Err(unsupported("group"));
    }
    cx.scope.new_table(kinds);
    cx.scope.nulls = true;
    cx.scope.capped = true;
    *columns = Some(names.clone());
    Ok(Does::Group(Group {
        by,
        aggs: collected.aggs,
        after,
        names,
    }))
}

/// `top 10 count() by a`: the groups with the greatest score, and their rank.
// unproved(library): it reads a `rowan` tree or the catalogue
fn top(cx: &mut Cx, of: &ast::TopStage, columns: &mut Option<Vec<String>>) -> Result<Does, Unread> {
    let n = of
        .number_token()
        .and_then(|token| token.text().replace('_', "").parse::<u32>().ok())
        .filter(|n| *n > 0);
    let mut scores = of.assignments();
    let (score, more) = (scores.next(), scores.next());
    let scoring = score.as_ref().and_then(ast::Assignment::value).map(strip);
    let call = match &scoring {
        Some(ast::Expr::Call(call)) => call.name(),
        _ => None,
    };
    let (Some(n), Some(score), Some(scoring), Some(call), None) = (n, score, scoring, call, more)
    else {
        return Err(unsupported("top"));
    };
    let written = call.text().trim_start_matches('.').to_ascii_lowercase();
    let function = written.rsplit('.').next().unwrap_or_default();
    if !matches!(function, "count" | "sum" | "min" | "max") {
        return Err(closed("top"));
    }
    let estimated = matches!(function, "count" | "sum");
    let mut column = assigned_name(&score);
    if estimated {
        column.push_str(" (estimated)");
    }
    let mut by_kinds = Vec::new();
    let keys = of.by_clause().into_iter().flat_map(|by| by.assignments());
    let by = sets(cx, keys, &mut by_kinds);
    cx.group = Some(Collected::of(spanned(scoring.syntax()), column.clone()));
    let value = part(&scoring, MOST_LEVELS, cx);
    let holds = cx.kind(&value);
    let mut collected = cx.group.take().unwrap_or_default();
    let score = collected
        .aggs
        .pop()
        .filter(|agg| agg.column == column && !matches!(agg.gives, Gives::Unread(_)));
    let Some(score) = score else {
        return Err(unsupported("top"));
    };
    let mut kinds = vec![
        (column.clone(), holds),
        ("rank".to_owned(), Some(Kind::Sure)),
    ];
    kinds.append(&mut by_kinds);
    let mut names: Vec<String> = by.iter().map(|set| set.name.clone()).collect();
    names.push(column);
    names.push("rank".to_owned());
    if !named_once(&names) {
        return Err(unsupported("top"));
    }
    cx.scope.new_table(kinds);
    cx.scope.nulls = true;
    cx.scope.capped = true;
    *columns = Some(names.clone());
    Ok(Does::Top(Top {
        n,
        by,
        score,
        estimated,
        names,
    }))
}

/// `sort a, -b`.
// unproved(library): it reads a `rowan` tree or the catalogue
fn sort(cx: &mut Cx, of: &ast::SortStage) -> Result<Does, Unread> {
    let mut keys = Vec::new();
    for key in of.sort_keys() {
        // `sort x desc`: SentinelOne refuses the query.
        if key.direction_token().is_some() {
            return Err(closed("sort"));
        }
        let Some(expr) = key.expr() else { continue };
        let descends = key.sign().is_some_and(|sign| sign.kind() == K::MINUS);
        let value = part(&expr, MOST_LEVELS, cx);
        keys.extend(cx.sort_keys(value, descends));
    }
    cx.scope.capped = true;
    Ok(Does::Sort(keys))
}

/// `limit n`.
// unproved(library): it reads a `rowan` tree or the catalogue
fn limit(cx: &mut Cx, of: &ast::LimitStage) -> Result<Does, Unread> {
    let n = match of.number_token() {
        Some(token) => Some(
            token
                .text()
                .replace('_', "")
                .parse::<u32>()
                .map_err(|_| unsupported("limit"))?,
        ),
        None => None,
    };
    cx.scope.capped = true;
    cx.scope.nulls = true;
    Ok(Does::Limit(n))
}

verus! {

/// A part of a format as it is read, over characters.
#[cfg(verus_keep_ghost)]
enum Cut {
    Text(Seq<char>),
    Column(Seq<char>, Taken),
}

/// What a column of a format takes.
#[cfg(verus_keep_ghost)]
enum Taken {
    Unsaid,
    Digits,
    Identifier,
    Regex(Seq<char>),
}

spec fn cut_of(piece: Piece) -> Cut {
    match piece {
        Piece::Text(text) => Cut::Text(text@),
        Piece::Column(name, flag) => Cut::Column(
            name@,
            match flag {
                Flag::Unsaid => Taken::Unsaid,
                Flag::Digits => Taken::Digits,
                Flag::Identifier => Taken::Identifier,
                Flag::Regex(pattern) => Taken::Regex(pattern@),
            },
        ),
    }
}

spec fn cuts(pieces: Seq<Piece>) -> Seq<Cut> {
    pieces.map_values(|piece: Piece| cut_of(piece))
}

/// The text that waits, as a part: none where it is empty.
spec fn held(text: Seq<char>) -> Seq<Cut> {
    if text.len() == 0 {
        Seq::empty()
    } else {
        seq![Cut::Text(text)]
    }
}

/// Whether `with` is written at `at`.
spec fn written(of: Seq<char>, at: int, with: Seq<char>) -> bool {
    0 <= at && at + with.len() <= of.len() && of.subrange(at, at + with.len()) == with
}

/// The brace that ends a pattern from `at`: the first `}` that closes none of the `{` in it,
/// where a backslash takes the next character.
spec fn brace_at(of: Seq<char>, at: int, depth: int, escaped: bool) -> Option<int>
    decreases of.len() - at,
{
    if !(0 <= at < of.len()) {
        None
    } else if escaped {
        brace_at(of, at + 1, depth, false)
    } else if of[at] == '\\' {
        brace_at(of, at + 1, depth, true)
    } else if of[at] == '{' {
        brace_at(of, at + 1, depth + 1, false)
    } else if of[at] == '}' && depth == 0 {
        Some(at)
    } else if of[at] == '}' {
        brace_at(of, at + 1, depth - 1, false)
    } else {
        brace_at(of, at + 1, depth, false)
    }
}

/// Where the name from `at` ends: at a `$`, a `{`, a `=` or the end of the format.
spec fn name_end(of: Seq<char>, at: int) -> int
    decreases of.len() - at,
{
    if !(0 <= at < of.len()) || of[at] == '$' || of[at] == '{' || of[at] == '=' {
        at
    } else {
        name_end(of, at + 1)
    }
}

/// The column that is written from `from`, after its `$`: its name, what it takes, and where
/// the text goes on. `$name$`, `$name=digits$`, `$name=identifier$` or `$name{regex=…}$`.
spec fn column_at(of: Seq<char>, from: int) -> Option<(Seq<char>, Taken, int)> {
    let end = name_end(of, from);
    let name = of.subrange(from, end);
    if end >= of.len() || end == from {
        None
    } else if written(of, end, "{regex="@) {
        match brace_at(of, end + 7, 0, false) {
            Some(brace) => if brace + 1 < of.len() && of[brace + 1] == '$' {
                Some((name, Taken::Regex(of.subrange(end + 7, brace)), brace + 2))
            } else {
                None
            },
            None => None,
        }
    } else if written(of, end, "=digits$"@) {
        Some((name, Taken::Digits, end + 8))
    } else if written(of, end, "=identifier$"@) {
        Some((name, Taken::Identifier, end + 12))
    } else if of[end] == '$' {
        Some((name, Taken::Unsaid, end + 1))
    } else {
        None
    }
}

/// The parts from `at`, with `text` waiting before them. `$$` is the text `\$`, and `$` at the
/// end of the format; what is not a `$` is text; a `$` else begins a column. Texts that touch
/// are one part, and none is empty. `None` where a column is not written as one.
spec fn reading(of: Seq<char>, at: int, text: Seq<char>) -> Option<Seq<Cut>>
    decreases of.len() - at,
{
    if !(0 <= at < of.len()) {
        Some(held(text))
    } else if of[at] != '$' {
        reading(of, at + 1, text.push(of[at]))
    } else if at + 1 < of.len() && of[at + 1] == '$' {
        reading(
            of,
            at + 2,
            text + if at + 2 == of.len() {
                seq!['$']
            } else {
                seq!['\\', '$']
            },
        )
    } else {
        match column_at(of, at + 1) {
            Some((name, taken, next)) => if at < next <= of.len() {
                after(held(text).push(Cut::Column(name, taken)), reading(of, next, Seq::empty()))
            } else {
                None
            },
            None => None,
        }
    }
}

/// Some parts before what is read after them.
spec fn after(before: Seq<Cut>, rest: Option<Seq<Cut>>) -> Option<Seq<Cut>> {
    match rest {
        Some(rest) => Some(before + rest),
        None => None,
    }
}

} // verus!
/// The characters of a text.
#[verus_spec(r => ensures r@ == text@)]
fn chars_of(text: &str) -> Vec<char> {
    let mut all: Vec<char> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            all@ == text@.take(iter.index() as int),
    ))]
    for c in text.chars() {
        all.push(c);
        proof! { assert(all@ =~= text@.take(iter.index() as int + 1)); }
    }
    proof! { assert(text@.take(text@.len() as int) =~= text@); }
    all
}

/// The text of the characters from `from` to `to`.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == of@.subrange(from as int, to as int),
)]
fn text_of(of: &[char], from: usize, to: usize) -> String {
    let mut text = String::new();
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= to <= of@.len(),
            text@ == of@.subrange(from as int, at as int),
        decreases to - at,
    ))]
    while at < to {
        text.push(of[at]);
        at += 1;
        proof! { assert(text@ =~= of@.subrange(from as int, at as int)); }
    }
    text
}

/// Whether `with` is written at `at`.
#[verus_spec(r =>
    requires
        at <= of@.len(),
    ensures
        r == written(of@, at as int, with@),
)]
fn is_written(of: &[char], at: usize, with: &str) -> bool {
    let len = with.unicode_len();
    if len > of.len() - at {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len == with@.len(),
            at + len <= of@.len(),
            forall|k: int| 0 <= k < i ==> of@[at + k] == #[trigger] with@[k],
        decreases len - i,
    ))]
    while i < len {
        proof! { assert(of.len() == of@.len()); }
        if of[at + i] != with.get_char(i) {
            proof! { assert(of@.subrange(at as int, at + len)[i as int] != with@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(of@.subrange(at as int, at + len) =~= with@); }
    true
}

/// The column that is written from `from`: its name, what it takes, and where the text goes
/// on.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        match r {
            Some(found) => column_at(of@, from as int) == Some(
                (found.0@, cut_of(Piece::Column(found.0, found.1))->Column_1, found.2 as int),
            ) && from <= found.2 <= of@.len(),
            None => column_at(of@, from as int) is None,
        },
)]
fn column(of: &[char], from: usize) -> Option<(String, Flag, usize)> {
    let mut end = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= end <= of@.len(),
            name_end(of@, from as int) == name_end(of@, end as int),
        decreases of@.len() - end,
    ))]
    while end < of.len() && !matches!(of[end], '$' | '{' | '=') {
        end += 1;
    }
    if end >= of.len() || end == from {
        return None;
    }
    let name = text_of(of, from, end);
    proof! {
        reveal_strlit("{regex=");
        reveal_strlit("=digits$");
        reveal_strlit("=identifier$");
    }
    let (flag, next) = if is_written(of, end, "{regex=") {
        let brace = closing_brace(of, end + 7)?;
        if brace + 1 >= of.len() || of[brace + 1] != '$' {
            return None;
        }
        (Flag::Regex(text_of(of, end + 7, brace)), brace + 2)
    } else if is_written(of, end, "=digits$") {
        (Flag::Digits, end + 8)
    } else if is_written(of, end, "=identifier$") {
        (Flag::Identifier, end + 12)
    } else if of[end] == '$' {
        (Flag::Unsaid, end + 1)
    } else {
        return None;
    };
    Some((name, flag, next))
}

/// The parts of a format: `$$` is a `$`, and at the end it is the end of the line.
#[verus_spec(r =>
    ensures
        match r {
            Some(found) => reading(format@, 0, Seq::empty()) == Some(cuts(found@)),
            None => reading(format@, 0, Seq::empty()) is None,
        },
)]
fn pieces(format: &str) -> Option<Vec<Piece>> {
    let of = chars_of(format);
    let mut found: Vec<Piece> = Vec::new();
    let mut text = String::new();
    let mut at = 0;
    proof! {
        reveal_strlit("$");
        reveal_strlit("\\$");
        assert("$"@ =~= seq!['$']);
        assert("\\$"@ =~= seq!['\\', '$']);
        assert(cuts(found@) =~= Seq::empty());
        if let Some(all) = reading(of@, 0, text@) {
            assert(cuts(found@) + all =~= all);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= of@.len(),
            of@ == format@,
            "$"@ == seq!['$'],
            "\\$"@ == seq!['\\', '$'],
            reading(of@, 0, Seq::empty()) == after(cuts(found@), reading(of@, at as int, text@)),
        decreases of@.len() - at,
    ))]
    while at < of.len() {
        if of[at] != '$' {
            text.push(of[at]);
            at += 1;
        } else if at + 1 < of.len() && of[at + 1] == '$' {
            text.push_str(if at + 2 == of.len() { "$" } else { "\\$" });
            at += 2;
        } else {
            let (name, flag, next) = column(&of, at + 1)?;
            proof_decl! { let ghost (was, waiting) = (found@, text@); }
            if !text.is_empty() {
                found.push(Piece::Text(text));
                text = String::new();
            }
            found.push(Piece::Column(name, flag));
            proof! {
                let column = cut_of(found@.last());
                assert(cuts(found@) =~= cuts(was) + held(waiting).push(column));
                if let Some(rest) = reading(of@, next as int, Seq::empty()) {
                    assert(cuts(was) + (held(waiting).push(column) + rest) =~= cuts(found@)
                        + rest);
                }
                assert(text@ =~= Seq::empty());
            }
            at = next;
        }
    }
    proof_decl! { let ghost (was, waiting) = (found@, text@); }
    if !text.is_empty() {
        found.push(Piece::Text(text));
    }
    proof! { assert(cuts(found@) =~= cuts(was) + held(waiting)); }
    Some(found)
}

/// The brace that ends the pattern of a `{regex=…}` flag, which begins at `from`.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        match r {
            Some(brace) => brace_at(of@, from as int, 0, false) == Some(brace as int)
                && from <= brace < of@.len(),
            None => brace_at(of@, from as int, 0, false) is None,
        },
)]
fn closing_brace(of: &[char], from: usize) -> Option<usize> {
    let mut depth = 0_usize;
    let mut escaped = false;
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= of@.len(),
            depth <= at - from,
            brace_at(of@, from as int, 0, false)
                == brace_at(of@, at as int, depth as int, escaped),
        decreases of@.len() - at,
    ))]
    while at < of.len() {
        if escaped {
            escaped = false;
        } else if of[at] == '\\' {
            escaped = true;
        } else if of[at] == '{' {
            depth += 1;
        } else if of[at] == '}' {
            if depth == 0 {
                return Some(at);
            }
            depth -= 1;
        }
        at += 1;
    }
    None
}

/// `parse "format" from field`.
// unproved(library): it reads a `rowan` tree or the catalogue
fn parse(
    cx: &mut Cx,
    of: &ast::ParseStage,
    at: ByteSpan,
    columns: &mut Option<Vec<String>>,
) -> Result<Does, Unread> {
    let mut formats = of.literals();
    let (format, more) = (formats.next(), formats.next());
    let format = format.and_then(|of| match literal(&of) {
        Some(Literal::Text(format)) => Some(format),
        _ => None,
    });
    let mut froms = of.from_clauses();
    let (from, again) = (froms.next(), froms.next());
    let (Some(format), None, None) = (format, more, again) else {
        return Err(unsupported("parse"));
    };
    let pieces = pieces(&format)
        .filter(|_| format.len() <= FORMAT_MOST)
        .ok_or(closed("parse"))?;
    let names: Vec<String> = pieces
        .iter()
        .filter_map(|piece| match piece {
            Piece::Column(name, _) => Some(name.clone()),
            Piece::Text(_) => None,
        })
        .collect();
    // Two placeholders of one name would set one column twice.
    if names.is_empty() || names.len() > FIELDS_MOST || !named_once(&names) {
        return Err(closed("parse"));
    }
    let from = match from.and_then(|from| from.expr()) {
        Some(from) => part(&from, MOST_LEVELS, cx),
        None => Part {
            at,
            says: cx.name("message".to_owned(), at, MOST_LEVELS),
        },
    };
    if let Some(columns) = columns {
        columns.retain(|column| !names.contains(column));
        columns.extend(names.iter().cloned());
    }
    for name in &names {
        cx.scope.defines(name, Some(Kind::Text));
    }
    Ok(Does::Parse(from, pieces))
}
