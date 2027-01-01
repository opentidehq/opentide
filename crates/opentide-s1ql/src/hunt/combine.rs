//! What puts rows together: `join`, `union`, and the tables of `lookup` and
//! `dataset`.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use std::collections::HashSet;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;

use super::context::{Cx, Kind};
use super::read::{MOST_QUERIES, Made, closed, pipeline, unsupported};
use super::{Branch, Does, Given, How, Hunt, Join, Keeps, Key, Lookup, Unread};
use crate::ast;
use crate::reading::{MOST_LEVELS, Part, field_name, part, spanned, strip, unescape, unquote};
use crate::syntax::{SyntaxKind as K, SyntaxToken};

/// The text a token names something by, quoted or not.
pub(super) fn named(token: &SyntaxToken) -> String {
    unquote(token).unwrap_or_else(|| unescape(token.text().trim_matches('`')))
}

/// The name a lookup, a dataset or a table to save is given.
pub(super) fn source_text(of: &ast::SourceName) -> String {
    of.string_token()
        .or_else(|| of.raw_string_token())
        .or_else(|| of.triple_string_token())
        .and_then(|token| unquote(&token))
        .unwrap_or_else(|| of.syntax().text().to_string().trim().to_owned())
}

/// The names that the commands read, up to the first that sets the columns.
pub(super) fn read_columns(stages: &[ast::Stage]) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = HashSet::new();
    for stage in stages {
        for node in stage.syntax().descendants() {
            if let Some(field) = ast::Field::cast(node)
                && let Some(name) = field_name(&field)
                && !name.starts_with('$')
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
// unproved(library): it reads a `rowan` tree or the catalogue
pub(super) fn lookup(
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
        let name = named(name);
        if name.starts_with('$') {
            return Err(unsupported("lookup"));
        }
        taken.push((named(column), name));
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
// unproved(library): it reads a `rowan` tree or the catalogue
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
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    fn kind(&self, column: &str) -> Option<Kind> {
        let found = self.kinds.iter().find(|(name, _)| name == column);
        found.and_then(|(_, kind)| *kind)
    }

    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    fn has(&self, column: &str) -> bool {
        self.columns.iter().any(|given| given.name == column)
    }

    /// Makes a column that is a time the number it is.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    fn untimed(&mut self, column: &str) {
        for (name, kind) in &mut self.kinds {
            if name == column && *kind == Some(Kind::Time) {
                *kind = Some(Kind::Sure);
                for given in &mut self.columns {
                    given.counted |= given.name == column;
                }
            }
        }
    }

    // unproved(pending #5731): what a hunt's commands say of its names is not proved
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
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn agreed(queries: &[Query]) -> Kinds {
    let mut found: Kinds = Vec::new();
    for (name, kind) in queries.iter().flat_map(|query| &query.kinds) {
        match found.iter_mut().find(|(have, _)| have == name) {
            Some((_, have)) => *have = have.zip(*kind).and_then(|(a, b)| a.agrees(b)),
            None => found.push((name.clone(), *kind)),
        }
    }
    found
}

/// The names of the columns of several queries, each once.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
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
// unproved(library): it reads a `rowan` tree or the catalogue
fn branch(cx: &mut Cx, of: &ast::Branch) -> (Cx, Made) {
    let mut inner = cx.inner();
    let stages: Vec<ast::Stage> = of.stages().collect();
    let at = spanned(of.syntax());
    let made = pipeline(&mut inner, of.expr(), &stages, at, MOST_LEVELS);
    cx.scope.stored.extend(inner.scope.stored.iter().cloned());
    (inner, made)
}

/// The query that gives all of these columns by name.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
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
// unproved(library): it reads a `rowan` tree or the catalogue
pub(super) fn join(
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
    if links_twice(&on) {
        return Err(closed("join"));
    }
    key_times(&mut queries, &on);
    if !prefix(&mut queries, &on) || shares_a_name(&queries, &on) {
        return Err(closed("join"));
    }
    let names = all_columns(&queries);
    if names.iter().any(|name| name.starts_with('$')) {
        return Err(unsupported("join"));
    }
    *columns = Some(names);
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
// unproved(library): it reads a `rowan` tree or the catalogue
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
// unproved(pending #5731): what a hunt's commands say of its names is not proved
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

/// Whether two columns of one query are keys for the same column of another: "You cannot link two
/// fields of the same query" (the reference), as `a.x = b.y, b.y = a.z` does.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn links_twice(keys: &[Vec<String>]) -> bool {
    let count = keys.first().map_or(0, Vec::len);
    (0..count).any(|later| {
        (0..later).any(|earlier| {
            let mut same = keys.iter().map(|keys| keys.get(earlier) == keys.get(later));
            let first = same.next();
            same.any(|same| Some(same) != first)
        })
    })
}

/// Whether a column that is no key has the name of another once [`prefix`] has named them: a query
/// `a` with the columns `x` and `a.x`. SentinelOne refuses a name of a query that is one of a field.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn shares_a_name(queries: &[Query], keys: &[Vec<String>]) -> bool {
    queries
        .iter()
        .zip(keys)
        .enumerate()
        .any(|(index, (query, keys))| {
            query.columns.iter().enumerate().any(|(place, given)| {
                let is_key = keys.contains(&given.name);
                queries.iter().enumerate().any(|(other, query)| {
                    query.columns.iter().enumerate().any(|(at, with)| {
                        let itself = other == index && at == place;
                        let keyed = other != index && is_key;
                        !itself && !keyed && with.name == given.name
                    })
                })
            })
        })
}

/// A key that is a time in one query and not in another is the number it is.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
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
// unproved(pending #5731): what a hunt's commands say of its names is not proved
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
// unproved(library): it reads a `rowan` tree or the catalogue
pub(super) fn union(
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
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn of_events(inner: &Cx, hunt: Hunt) -> Query {
    let mut query = named_query(inner, None, hunt, &inner.scope.defined);
    if inner.scope.raw("timestamp") {
        query.gives("$time", "timestamp", Some(Kind::Time));
    }
    if inner.scope.raw("message") {
        query.gives("message", "message", None);
    }
    query
}
