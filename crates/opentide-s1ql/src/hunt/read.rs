//! A hunt read into plain data: its source, and its commands in turn with what each
//! says of the names after it.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use std::collections::HashSet;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;

use super::context::{Collected, Cx, Kind};
use super::{
    Branch, Does, Flag, Given, Group, How, Hunt, Join, Keeps, Key, Lookup, Piece, Set, Stage,
    Start, Top, Unread,
};
use crate::ast;
use crate::reading::{
    Literal, MOST_LEVELS, Part, Says, field_name, literal, part, spanned, strip, unescape, unquote,
};
use crate::syntax::{SyntaxKind as K, SyntaxToken};

/// The pipelines inside one another that are read: a join's queries, a union's and a
/// subquery's.
const MOST_PIPELINES: u32 = 4;

/// The most queries a `join` or a `union` takes.
const MOST_QUERIES: usize = 10;

/// The longest format of `parse` that is read, in bytes.
const FORMAT_MOST: usize = 2000;

/// The most fields one format may name.
const FIELDS_MOST: usize = 32;

/// What a hunt says; `None` where it has neither a filter nor a command.
#[must_use]
pub fn read(query: &ast::Query) -> Option<Hunt> {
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
const fn unsupported(name: &'static str) -> Unread {
    Unread {
        name,
        closed: false,
    }
}

/// A command whose effect SentinelOne keeps to itself.
const fn closed(name: &'static str) -> Unread {
    Unread { name, closed: true }
}

/// One query, read in a context of its own, which then says what its commands say of
/// its names.
pub(super) fn pipeline(
    cx: &mut Cx,
    initial: Option<ast::Expr>,
    stages: &[ast::Stage],
    at: ByteSpan,
    levels: u32,
) -> Made {
    if cx.nesting >= MOST_PIPELINES {
        let start = Start::Unread(unsupported("nesting"), at);
        let stages = Vec::new();
        return Made {
            hunt: Hunt { at, start, stages },
            columns: None,
        };
    }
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
            cx.scope.piped = true;
            (start, rest)
        }
        None => {
            let filter = initial.map(|filter| {
                cx.filter = true;
                let filter = part(&filter, levels, cx);
                cx.filter = false;
                filter
            });
            let within = std::mem::take(&mut cx.within);
            (Start::Events(filter, within), stages)
        }
    };
    let stages = rest.iter().map(|of| stage(cx, of, &mut columns)).collect();
    cx.nesting -= 1;
    Made {
        hunt: Hunt { at, start, stages },
        columns,
    }
}

/// The rows are no longer the events', and nothing is known of their columns.
fn opaque(cx: &mut Cx, columns: &mut Option<Vec<String>>) {
    cx.scope.new_table(Vec::new());
    cx.scope.capped = true;
    cx.windows = None;
    cx.within.clear();
    *columns = None;
}

/// The command that the rows of a query come from.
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
    cx.scope.piped = true;
    cx.assigned.clear();
    Stage {
        at,
        windows,
        within,
        does,
    }
}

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

/// Whether every column a command makes has a name, and each a name of its own.
fn named_once<'n>(names: impl IntoIterator<Item = &'n String>) -> bool {
    let mut seen = HashSet::new();
    names
        .into_iter()
        .all(|name| !name.is_empty() && seen.insert(name.as_str()))
}

/// The assignments that have a value, each read, and what each holds.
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
    for (name, kind) in kinds {
        if let Some(columns) = columns
            && !columns.contains(&name)
        {
            columns.push(name.clone());
        }
        cx.scope.defines(&name, kind);
    }
    cx.scope.copied.extend(copied);
    Ok(Does::Let(set, expanded))
}

/// `group a, b by c, d`.
fn group(
    cx: &mut Cx,
    of: &ast::GroupStage,
    columns: &mut Option<Vec<String>>,
) -> Result<Does, Unread> {
    let mut kinds = Vec::new();
    let keys = of.by_clause().into_iter().flat_map(|by| by.assignments());
    let by = sets(cx, keys, &mut kinds);
    let mut names: Vec<String> = by.iter().map(|set| set.name.clone()).collect();
    cx.group = Some(Collected::default());
    let mut after = Vec::new();
    for one in of.assignments() {
        let name = assigned_name(&one);
        let Some(value) = one.value().map(strip) else {
            continue;
        };
        names.push(name.clone());
        if let Some(group) = &mut cx.group {
            let whole = matches!(value, ast::Expr::Call(_));
            group.direct = whole.then(|| (spanned(value.syntax()), name.clone()));
        }
        let value = part(&value, MOST_LEVELS, cx);
        kinds.push((name.clone(), cx.kind(&value)));
        if !matches!(&value.says, Says::Column(column, _) if *column == name) {
            after.push(Set { name, value });
        }
    }
    let collected = cx.group.take().unwrap_or_default();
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
    let score = collected.aggs.pop().filter(|agg| agg.column == column);
    let Some(score) = score else {
        return Err(unsupported("top"));
    };
    let mut kinds = vec![
        (column.clone(), holds),
        ("rank".to_owned(), Some(Kind::Number)),
    ];
    kinds.append(&mut by_kinds);
    let mut names: Vec<String> = by.iter().map(|set| set.name.clone()).collect();
    names.push(column);
    names.push("rank".to_owned());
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
fn sort(cx: &mut Cx, of: &ast::SortStage) -> Result<Does, Unread> {
    let mut keys = Vec::new();
    for key in of.sort_keys() {
        // `sort x desc`: SentinelOne refuses the query.
        if key.direction_token().is_some() {
            return Err(closed("sort"));
        }
        let Some(expr) = key.expr() else { continue };
        let descends = key.sign().is_some_and(|sign| sign.kind() == K::MINUS);
        keys.push((part(&expr, MOST_LEVELS, cx), descends));
    }
    cx.scope.capped = true;
    Ok(Does::Sort(keys))
}

/// `limit n`.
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

/// The parts of a format: `$$` is a `$`, and at the end it is the end of the line.
fn pieces(format: &str) -> Option<Vec<Piece>> {
    let mut found = Vec::new();
    let mut text = String::new();
    let mut rest = format;
    while let Some((before, after)) = rest.split_once('$') {
        text.push_str(before);
        rest = after;
        if let Some(after) = rest.strip_prefix('$') {
            text.push_str(if after.is_empty() { "$" } else { "\\$" });
            rest = after;
            continue;
        }
        let (name, after) = rest.split_at_checked(rest.find(['$', '{', '='])?)?;
        if name.is_empty() {
            return None;
        }
        rest = after;
        let flag = if let Some(after) = rest.strip_prefix("{regex=") {
            let (pattern, after) = closing_brace(after)?;
            rest = after.strip_prefix('$')?;
            Flag::Regex(pattern.to_owned())
        } else if let Some(after) = rest.strip_prefix("=digits$") {
            rest = after;
            Flag::Digits
        } else if let Some(after) = rest.strip_prefix("=identifier$") {
            rest = after;
            Flag::Identifier
        } else {
            rest = rest.strip_prefix('$')?;
            Flag::Unsaid
        };
        if !text.is_empty() {
            found.push(Piece::Text(std::mem::take(&mut text)));
        }
        found.push(Piece::Column(name.to_owned(), flag));
    }
    text.push_str(rest);
    if !text.is_empty() {
        found.push(Piece::Text(text));
    }
    Some(found)
}

/// The pattern of a `{regex=…}` flag and what follows its brace.
fn closing_brace(of: &str) -> Option<(&str, &str)> {
    let mut depth = 0_usize;
    let mut escaped = false;
    for (at, c) in of.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '{' => depth += 1,
            '}' if depth == 0 => {
                let (pattern, after) = of.split_at_checked(at)?;
                return Some((pattern, after.strip_prefix('}')?));
            }
            '}' => depth -= 1,
            _ => {}
        }
    }
    None
}

/// `parse "format" from field`.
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

/// The text a token names something by, quoted or not.
fn named(token: &SyntaxToken) -> String {
    unquote(token).unwrap_or_else(|| unescape(token.text().trim_matches('`')))
}

/// The name a lookup, a dataset or a table to save is given.
fn source_text(of: &ast::SourceName) -> String {
    of.string_token()
        .or_else(|| of.raw_string_token())
        .or_else(|| of.triple_string_token())
        .and_then(|token| unquote(&token))
        .unwrap_or_else(|| of.syntax().text().to_string().trim().to_owned())
}

/// The names that the commands read, up to the first that sets the columns.
fn read_columns(stages: &[ast::Stage]) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = HashSet::new();
    for stage in stages {
        for node in stage.syntax().descendants() {
            if let Some(field) = ast::Field::cast(node)
                && let Some(name) = field_name(&field)
                && seen.insert(name.clone())
            {
                names.push(name);
            }
        }
        if matches!(
            stage,
            ast::Stage::ColumnsStage(_) | ast::Stage::GroupStage(_) | ast::Stage::TopStage(_)
        ) {
            break;
        }
    }
    names
}

/// `lookup a, b from table by key = field`.
fn lookup(
    cx: &mut Cx,
    of: &ast::LookupStage,
    at: ByteSpan,
    columns: &mut Option<Vec<String>>,
) -> Result<Does, Unread> {
    let mut taken = Vec::new();
    for one in of.lookup_columns() {
        // `name=column`: the typed node's two tokens are of the same kinds.
        let tokens: Vec<SyntaxToken> = one
            .syntax()
            .children_with_tokens()
            .filter_map(NodeOrToken::into_token)
            .filter(|token| {
                matches!(
                    token.kind(),
                    K::IDENT | K::BACKTICK_NAME | K::STRING | K::RAW_STRING | K::TRIPLE_STRING
                )
            })
            .collect();
        let (Some(name), Some(column)) = (tokens.first(), tokens.last()) else {
            return Err(unsupported("lookup"));
        };
        taken.push((named(column), named(name)));
    }
    let table = of
        .source_name()
        .map(|name| source_text(&name))
        .ok_or(unsupported("lookup"))?;
    let by = lookup_keys(cx, of, at).ok_or(unsupported("lookup"))?;
    for (_, name) in &taken {
        if let Some(columns) = columns
            && !columns.contains(name)
        {
            columns.push(name.clone());
        }
        cx.scope.defines(name, None);
    }
    cx.scope.nulls = true;
    Ok(Does::Lookup(Lookup { table, taken, by }))
}

/// The keys of a `lookup`: each column of the table, how it is compared, and the value
/// of the row, else its column of the same name. `None` where there is no key, two
/// ranges, or a mode that is not read.
fn lookup_keys(cx: &mut Cx, of: &ast::LookupStage, at: ByteSpan) -> Option<Vec<Key>> {
    let mut keys: Vec<Key> = Vec::new();
    for key in of.lookup_by().into_iter().flat_map(|by| by.lookup_keys()) {
        let column = key.column().map(|c| named(&c))?;
        let modifier = key
            .lookup_modifier_token()
            .map(|token| token.text().trim_start_matches(':').to_ascii_lowercase());
        let how = match (key.operator().map(|o| o.kind()), modifier.as_deref()) {
            (Some(K::EQ_ANYCASE), None) | (_, Some("anycase")) => How::Anycase,
            (_, Some("wildcard")) => How::Wildcard,
            (_, Some("cidr")) => How::Cidr,
            (_, None) => How::Exact,
            _ => return None,
        };
        let value = match key.value() {
            Some(value) => part(&value, MOST_LEVELS, cx),
            None => Part {
                at,
                says: cx.name(column.clone(), at, MOST_LEVELS),
            },
        };
        keys.push(Key { column, how, value });
    }
    let ranges = keys.iter().filter(|key| key.how == How::Cidr).count();
    let unnamed = keys.iter().any(|key| key.column.is_empty());
    (!unnamed && !keys.is_empty() && ranges <= 1).then_some(keys)
}

/// A query of a `join` or a `union` as it is put with the others.
struct Query {
    name: Option<String>,
    hunt: Hunt,
    columns: Vec<Given>,
    /// What each column is known to hold, by its name after.
    kinds: Kinds,
}

type Kinds = Vec<(String, Option<Kind>)>;

impl Query {
    fn kind(&self, column: &str) -> Option<Kind> {
        let found = self.kinds.iter().find(|(name, _)| name == column);
        found.and_then(|(_, kind)| *kind)
    }

    fn has(&self, column: &str) -> bool {
        self.columns.iter().any(|given| given.name == column)
    }

    /// Makes a column that is a time the number it is.
    fn untimed(&mut self, column: &str) {
        for (name, kind) in &mut self.kinds {
            if name == column && *kind == Some(Kind::Time) {
                *kind = Some(Kind::Number);
                for given in &mut self.columns {
                    given.counted |= given.name == column;
                }
            }
        }
    }

    fn gives(&mut self, from: &str, name: &str, kind: Option<Kind>) {
        self.columns.push(Given {
            from: from.to_owned(),
            name: name.to_owned(),
            counted: false,
        });
        self.kinds.push((name.to_owned(), kind));
    }

    fn branch(self) -> Branch {
        Branch {
            hunt: self.hunt,
            columns: self.columns,
        }
    }
}

/// What is known of the columns of several queries: what every query that has the
/// column says.
fn agreed(queries: &[Query]) -> Kinds {
    let mut found: Kinds = Vec::new();
    for (name, kind) in queries.iter().flat_map(|query| &query.kinds) {
        match found.iter_mut().find(|(have, _)| have == name) {
            Some((_, have)) if have != kind => *have = None,
            Some(_) => {}
            None => found.push((name.clone(), *kind)),
        }
    }
    found
}

/// The names of the columns of several queries, each once.
fn all_columns(queries: &[Query]) -> Vec<String> {
    let mut names = Vec::new();
    for given in queries.iter().flat_map(|query| &query.columns) {
        if !names.contains(&given.name) {
            names.push(given.name.clone());
        }
    }
    names
}

/// One query of a `join` or a `union`, and what its commands say of its names.
fn branch(cx: &Cx, of: &ast::Branch) -> (Cx, Made) {
    let mut inner = cx.inner();
    let stages: Vec<ast::Stage> = of.stages().collect();
    let at = spanned(of.syntax());
    let made = pipeline(&mut inner, of.expr(), &stages, at, MOST_LEVELS);
    (inner, made)
}

/// The query that gives all of these columns by name.
fn named_query(inner: &Cx, name: Option<String>, hunt: Hunt, columns: &[String]) -> Query {
    let mut query = Query {
        name,
        hunt,
        columns: Vec::new(),
        kinds: Vec::new(),
    };
    for column in columns {
        query.gives(column, column, inner.scope.kinds.get(column).copied());
    }
    query
}

/// `join (…), (…) on x`.
fn join(
    cx: &mut Cx,
    of: &ast::JoinStage,
    at: ByteSpan,
    columns: &mut Option<Vec<String>>,
) -> Result<Join, Unread> {
    let words: Vec<String> = of
        .syntax()
        .children_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|token| token.kind() == K::JOIN_KIND)
        .map(|token| token.text().to_ascii_lowercase())
        .collect();
    let every = words.iter().any(|word| word == "sql");
    let mut kinds = words.iter().filter(|word| *word != "sql");
    let keeps = match (kinds.next().map(String::as_str), kinds.next()) {
        (None | Some("inner"), None) => Keeps::None,
        (Some("left"), None) => Keeps::Left,
        (Some("outer"), None) => Keeps::Both,
        _ => return Err(unsupported("join")),
    };
    if of.branches().count() > MOST_QUERIES || of.branches().count() < 2 {
        return Err(closed("join"));
    }
    let mut queries = Vec::new();
    for one in of.branches() {
        let (inner, made) = branch(cx, &one);
        // What the other rows' columns clash with is then not known.
        let names = made.columns.ok_or(unsupported("join"))?;
        let name = one.name().map(|name| named(&name));
        queries.push(named_query(&inner, name, made.hunt, &names));
    }
    let on = join_keys(of, &queries).ok_or(unsupported("join"))?;
    key_times(&mut queries, &on);
    if !prefix(&mut queries, &on) {
        return Err(closed("join"));
    }
    *columns = Some(all_columns(&queries));
    cx.scope.new_table(agreed(&queries));
    cx.scope.nulls = true;
    cx.scope.capped = true;
    Ok(Join {
        at,
        keeps,
        every,
        queries: queries.into_iter().map(Query::branch).collect(),
        on,
    })
}

/// The key columns of each query, as `on` names them: `x`, or `a.x = b.y` between two
/// queries. `None` where it is something else.
fn join_keys(of: &ast::JoinStage, queries: &[Query]) -> Option<Vec<Vec<String>>> {
    let mut keys: Vec<Vec<String>> = vec![Vec::new(); queries.len()];
    let Some(on) = of.on_clause() else {
        return Some(keys);
    };
    for expr in on.exprs().map(strip) {
        match &expr {
            ast::Expr::Field(field) => {
                let name = field_name(field)?;
                for (query, keys) in queries.iter().zip(&mut keys) {
                    if !query.has(&name) {
                        return None;
                    }
                    keys.push(name.clone());
                }
            }
            ast::Expr::Comparison(comparison) => {
                let ([first, second], [left_keys, right_keys]) = (queries, keys.as_mut_slice())
                else {
                    return None;
                };
                if !matches!(comparison.operator()?.kind(), K::EQ | K::EQ_EQ) {
                    return None;
                }
                let ast::Operand::Expr(rhs) = comparison.rhs()? else {
                    return None;
                };
                let (ast::Expr::Field(a), ast::Expr::Field(b)) =
                    (strip(comparison.lhs()?), strip(rhs))
                else {
                    return None;
                };
                let (a, b) = (field_name(&a)?, field_name(&b)?);
                let (left, right) =
                    sides(&a, &b, first, second).or_else(|| sides(&b, &a, first, second))?;
                left_keys.push(left);
                right_keys.push(right);
            }
            _ => return None,
        }
    }
    Some(keys)
}

/// `a` as a column of the first query and `b` of the second, each with or without its
/// query's name before it.
fn sides(a: &str, b: &str, first: &Query, second: &Query) -> Option<(String, String)> {
    let column = |name: &str, query: &Query| {
        let bare = query
            .name
            .as_ref()
            .and_then(|own| name.strip_prefix(own.as_str())?.strip_prefix('.'))
            .unwrap_or(name);
        query.has(bare).then(|| bare.to_owned())
    };
    Some((column(a, first)?, column(b, second)?))
}

/// A key that is a time in one query and not in another is the number it is.
fn key_times(queries: &mut [Query], keys: &[Vec<String>]) {
    let count = keys.first().map_or(0, Vec::len);
    for place in 0..count {
        let all_times = queries.iter().zip(keys).all(|(query, keys)| {
            keys.get(place)
                .is_none_or(|key| query.kind(key) == Some(Kind::Time))
        });
        if all_times {
            continue;
        }
        for (query, keys) in queries.iter_mut().zip(keys) {
            if let Some(key) = keys.get(place) {
                query.untimed(key);
            }
        }
    }
}

/// Puts the query's name before a column that two queries have and that is no key.
/// `false` where a query that has one has no name.
fn prefix(queries: &mut [Query], keys: &[Vec<String>]) -> bool {
    let all: Vec<Vec<String>> = queries
        .iter()
        .map(|query| query.columns.iter().map(|of| of.name.clone()).collect())
        .collect();
    for (index, (query, keys)) in queries.iter_mut().zip(keys).enumerate() {
        let twice = |column: &String| {
            !keys.contains(column)
                && all
                    .iter()
                    .enumerate()
                    .any(|(other, names)| other != index && names.contains(column))
        };
        for given in &mut query.columns {
            if !twice(&given.name) {
                continue;
            }
            let Some(name) = &query.name else {
                return false;
            };
            let new = format!("{name}.{}", given.name);
            for (column, _) in &mut query.kinds {
                if *column == given.name {
                    column.clone_from(&new);
                }
            }
            given.name = new;
        }
    }
    true
}

/// `union (…), (…)`: the rows of every query.
fn union(
    cx: &mut Cx,
    of: &ast::UnionStage,
    columns: &mut Option<Vec<String>>,
) -> Result<Vec<Branch>, Unread> {
    if of.branches().count() > MOST_QUERIES {
        return Err(closed("union"));
    }
    let mut queries = Vec::new();
    for one in of.branches() {
        let (inner, made) = branch(cx, &one);
        let query = match made.columns {
            Some(names) => named_query(&inner, None, made.hunt, &names),
            None if !inner.scope.fresh => of_events(&inner, made.hunt),
            None => return Err(unsupported("union")),
        };
        queries.push(query);
    }
    // A column that only one of them has as a time is a number in all.
    for (name, kind) in agreed(&queries) {
        if kind.is_none() {
            for query in &mut queries {
                query.untimed(&name);
            }
        }
    }
    *columns = Some(all_columns(&queries));
    cx.scope.new_table(agreed(&queries));
    cx.scope.capped = true;
    Ok(queries.into_iter().map(Query::branch).collect())
}

/// The columns a query of a `union` gives of events: what its commands defined, their
/// time and their message.
fn of_events(inner: &Cx, hunt: Hunt) -> Query {
    let defined: Vec<String> = inner.scope.defined.iter().cloned().collect();
    let mut query = named_query(inner, None, hunt, &defined);
    if inner.scope.raw("timestamp") {
        query.gives("$time", "timestamp", Some(Kind::Time));
    }
    if inner.scope.raw("message") {
        query.gives("message", "message", None);
    }
    query
}
