//! ES|QL (#4520): a pipeline of commands. Its profile is
//! `data/catalogs/esql/mir/`.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees; `crate::seal` checks what
//! comes out

mod expr;
mod stats;
pub(crate) mod value;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_esql::reading::{dissect_keys, grok_names, name, string_value};
use opentide_esql::{SyntaxKind as K, SyntaxNode, source_indices, syntax_tree};

use self::expr::{
    Column, Env, Lower, Rank, at, connectives, has, in_32_bits, inside, pure, read_by,
};
use self::stats::{end, expressions};
use self::value::{Ty, Val, grok, stored};
use crate::form::{
    Argument, Boxed, Constant, From, Keys, Limit, Op, Order, Plan, Predicate, Term, Why, under,
};
use crate::profile::{Lowers, Profile};
use crate::session::{Lowered, Refused, Session};
use crate::words::{
    BoxRows, Case, Clash, Dialect, Dir, DropKeep, JoinKind, ListKey, Maps, MissingKey, Place, Truth,
};

/// The columns that `IP_LOCATION`, without options, sets under its target.
const PLACE: &[&str] = &[
    "country_iso_code",
    "country_name",
    "continent_name",
    "region_iso_code",
    "region_name",
    "city_name",
    "location",
];

/// The columns that `URI_PARTS` sets under its target.
const URI: &[&str] = &[
    "domain",
    "fragment",
    "path",
    "extension",
    "port",
    "query",
    "scheme",
    "user_info",
    "username",
    "password",
];

/// The columns that `REGISTERED_DOMAIN` sets under its target.
const DOMAIN: &[&str] = &[
    "domain",
    "registered_domain",
    "top_level_domain",
    "subdomain",
];

/// The columns that `USER_AGENT`, without options, sets under its target.
const AGENT: &[&str] = &[
    "name",
    "version",
    "os.name",
    "os.version",
    "os.full",
    "device.name",
];

/// How many rows a query gives that states no `LIMIT`.
const DEFAULT_ROWS: u32 = 1_000;
/// How many one gives at most.
const MOST_ROWS: u32 = 10_000;

/// What ES|QL means.
static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[
        opentide_dataset::text!("data/catalogs/esql/mir/answers.toml"),
        opentide_dataset::text!("data/catalogs/esql/mir/functions.toml"),
    ])
    .unwrap_or_else(|wrong| unreachable!("a test reads the profile: {wrong}"))
});

/// The profile of the language.
#[must_use]
pub fn profile() -> &'static Profile {
    &PROFILE
}

/// What is known of a query beside its text.
#[derive(Debug, Clone, Copy, Default)]
pub struct Context {
    /// The `LIMIT` the rule's platform puts after every query, one with a
    /// `LIMIT` of its own too. Elastic Security's is the rule's `max_signals`
    /// and one (Kibana 9.5: `<query> | limit <max_signals + 1>`). It stands in
    /// the place of the engine's own.
    pub limit: Option<u32>,
}

/// An ES|QL query as a module.
///
/// # Errors
///
/// When it does not parse, or is no query.
pub fn lower(source: &str, context: Context) -> Result<Lowered, Refused> {
    let parsed = opentide_esql::parser::parse(source);
    if let Some(error) = parsed.errors.first() {
        return Err(Refused::Syntax(
            Some(ByteSpan::new(
                usize::from(error.gap.start()),
                usize::from(error.gap.end()),
            )),
            error.message.clone(),
        ));
    }
    let root = syntax_tree(source);
    let Some(query) = root.children().find(|n| n.kind() == K::QUERY) else {
        return Err(Refused::Empty);
    };
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let mut s = Session::new(profile(), source);
    connectives(&mut s, &query);
    for node in query.descendants() {
        if is_command(&node) && !wraps(&node, source) {
            s.stage(at(&node));
        }
    }
    let ecs = source_indices(source).is_some_and(|names| opentide_ecs::indices_are_ecs(&names));
    let mut lower = Lower {
        s,
        text: source,
        env: Env {
            ecs,
            ..Env::default()
        },
        aggs: None,
        named: 0,
        narrow: false,
        carried: Vec::new(),
        last_cut: context.limit.unwrap_or(DEFAULT_ROWS),
        choosing: false,
        several: false,
        under_not: false,
    };
    let mut pipe = Pipe::default();
    let commands = inside(&query);
    let main = lower.pipeline(&commands, None, &mut pipe);
    let main = lower.cut(main, &query, &mut pipe, context);
    // The result has these under the query's own names.
    let mut shown: Vec<(String, Term)> = Vec::new();
    for (name, column) in &lower.env.columns {
        if column.stored != stored(name) {
            shown.push((stored(name), Term::field(&column.stored, None)));
        }
    }
    shown.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let main = if shown.is_empty() {
        main
    } else {
        main.map(shown)
    };
    // A setting changes what the whole query means.
    let settings: Vec<_> = root
        .children()
        .filter(|n| n.kind() == K::SET_COMMAND)
        .collect();
    let main = settings.iter().fold(main, |main, set| {
        let args = vec![Argument::Of(Term::text(&lower.of(set)))];
        Plan::boxed(
            Boxed::new("SET", Why::Unsupported, args),
            vec![main],
            BoxRows::Any,
        )
        .at(at(set), &[])
    });
    if lower.narrow {
        lower.s.bound(
            "integer",
            Limit::by(From::Engine, i32::MAX.unsigned_abs()),
            "Elasticsearch gives null for a result of `integer` numbers past 32 bits; the module's numbers have 64.",
        );
    }
    lower.s.finish_boxing(main)
}

/// Whether a node is a command of a pipeline.
fn is_command(node: &SyntaxNode) -> bool {
    node.kind() != K::QUERY
        && node.parent().is_some_and(|parent| {
            matches!(
                parent.kind(),
                K::QUERY | K::SOURCE_SUBQUERY | K::FORK_BRANCH
            )
        })
}

/// Whether a command is a `FROM` of one subquery and of no index: it is that
/// subquery, which has its own stages.
fn wraps(node: &SyntaxNode, source: &str) -> bool {
    matches!(node.kind(), K::FROM_COMMAND | K::TS_COMMAND)
        && named(node, source).is_empty()
        && node
            .children()
            .filter(|n| n.kind() == K::SOURCE_SUBQUERY)
            .count()
            == 1
}

/// The indices a source command names.
fn named(from: &SyntaxNode, source: &str) -> Vec<String> {
    let mut out = Vec::new();
    for node in inside(from) {
        if node.kind() != K::INDEX_PATTERN {
            continue;
        }
        let raw = source
            .get(at(&node).start..at(&node).end)
            .unwrap_or_default();
        match string_value(raw) {
            // A blank one stays: Elasticsearch refuses the query for it.
            Some(of) => out.extend(of.split(',').map(|n| n.trim().to_owned())),
            None => out.push(raw.to_owned()),
        }
    }
    out
}

/// What a pipeline has at one point beside its columns.
#[derive(Default)]
struct Pipe {
    /// The columns a `SORT` put its keys in, which the next cut reads.
    order: Vec<(String, Dir, Place)>,
    /// The most rows there can be.
    most: Option<u32>,
}

impl Pipe {
    fn order(&self) -> Order {
        Order(
            self.order
                .iter()
                .map(|(name, dir, place)| (Term::field(name, None), (*dir).into(), (*place).into()))
                .collect(),
        )
    }

    fn at_most(&mut self, n: u32) {
        self.most = Some(self.most.map_or(n, |most| most.min(n)));
    }
}

impl Lower<'_> {
    /// Commands one after another. The first is the source, where no plan is
    /// given.
    fn pipeline(&mut self, commands: &[SyntaxNode], input: Option<Plan>, pipe: &mut Pipe) -> Plan {
        let mut plan = input;
        for (n, command) in commands.iter().enumerate() {
            let rest = commands.get(n + 1..).unwrap_or_default();
            let made = match plan.take() {
                None => self.source(command, pipe),
                Some(plan) => self.command(plan, command, rest, pipe),
            };
            let made = made.at(self.s.place(at(command)), self.s.via());
            plan = Some(self.s.eased(made));
        }
        plan.unwrap_or_else(|| Plan::values(Vec::new(), Vec::new()))
    }

    /// A query in parentheses, with columns of its own.
    fn subquery(&mut self, sub: &SyntaxNode) -> Plan {
        let commands = inside(sub);
        let indices: Vec<String> = commands
            .first()
            .map(|from| named(from, self.text))
            .unwrap_or_default();
        self.env = Env {
            ecs: !indices.is_empty() && opentide_ecs::indices_are_ecs(&indices),
            ..Env::default()
        };
        self.pipeline(&commands, None, &mut Pipe::default())
    }

    fn source(&mut self, command: &SyntaxNode, pipe: &mut Pipe) -> Plan {
        match command.kind() {
            K::FROM_COMMAND | K::TS_COMMAND => self.from(command),
            K::ROW_COMMAND => {
                pipe.most = Some(1);
                let row = Plan::values(Vec::new(), vec![Vec::new()]);
                self.eval(row, command)
            }
            _ => {
                self.env.open = true;
                self.boxed_stage(command, Vec::new(), None)
            }
        }
    }

    fn from(&mut self, command: &SyntaxNode) -> Plan {
        let mut inputs = Vec::new();
        let names = named(command, self.text);
        let mut env = std::mem::take(&mut self.env);
        env.open = true;
        env.clock = true;
        env.series = command.kind() == K::TS_COMMAND;
        let mut set = Vec::new();
        for metadata in inside(command) {
            if metadata.kind() != K::METADATA {
                continue;
            }
            for field in inside(&metadata) {
                let field = self.of(&field);
                let column = match field.as_str() {
                    "_id" => Column {
                        stored: "$id".to_owned(),
                        ty: Ty::Text,
                        one: true,
                    },
                    "_index" => Column {
                        stored: "$source".to_owned(),
                        ty: Ty::Text,
                        one: true,
                    },
                    // The engine makes these; no event has them.
                    _ => {
                        let of = Boxed::new(&field, Why::Closed, vec![Argument::Row]);
                        set.push((stored(&field), Term::boxed(of)));
                        Column::made(&field, Ty::Unknown, true)
                    }
                };
                env.columns.insert(field, column);
            }
        }
        if !names.is_empty() {
            let plan = Plan::source(&names).at(self.s.place(at(command)), self.s.via());
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            inputs.push((plan, env));
        }
        for sub in inside(command) {
            if sub.kind() == K::SOURCE_SUBQUERY {
                let plan = self.subquery(&sub);
                inputs.push((plan, std::mem::take(&mut self.env)));
            }
        }
        self.united(inputs)
    }

    /// The rows of several inputs, each column under one name.
    fn united(&mut self, inputs: Vec<(Plan, Env)>) -> Plan {
        let mut names: Vec<String> = Vec::new();
        for (_, env) in &inputs {
            names.extend(env.columns.keys().cloned());
            if env.clock {
                names.push("@timestamp".to_owned());
            }
        }
        names.sort_unstable();
        names.dedup();
        let known = |env: &Env, name: &str| {
            env.columns.contains_key(name) || (env.clock && name == "@timestamp")
        };
        let mut env = Env {
            open: inputs.iter().any(|(_, env)| env.open),
            clock: false,
            ecs: inputs.iter().all(|(_, env)| env.ecs || !env.open),
            series: inputs.iter().any(|(_, env)| env.series),
            ..Env::default()
        };
        let mut sets: Vec<Vec<(String, Term)>> = inputs.iter().map(|_| Vec::new()).collect();
        for name in names {
            let of: Vec<Option<Column>> = inputs
                .iter()
                .map(|(_, env)| known(env, &name).then(|| env.column(&name)))
                .collect();
            let there: Vec<&Column> = of.iter().flatten().collect();
            let Some(first) = there.first() else { continue };
            let same = there.iter().all(|c| c.stored == first.stored)
                && (there.len() == of.len() || first.stored == stored(&name));
            let column = Column {
                stored: if same {
                    first.stored.clone()
                } else {
                    stored(&name)
                },
                ty: if there.iter().all(|c| c.ty == first.ty)
                    && (there.len() == of.len() || !env.open)
                {
                    first.ty
                } else {
                    Ty::Unknown
                },
                one: there.iter().all(|c| c.one) && (there.len() == of.len() || !env.open),
            };
            for (set, one) in sets.iter_mut().zip(&of) {
                if let Some(one) = one.as_ref().filter(|one| one.stored != column.stored) {
                    set.push((column.stored.clone(), Term::field(&one.stored, None)));
                }
            }
            env.columns.insert(name, column);
        }
        let mut plans: Vec<Plan> = inputs
            .into_iter()
            .zip(sets)
            .map(|((plan, _), set)| if set.is_empty() { plan } else { plan.map(set) })
            .collect();
        self.env = env;
        match plans.pop() {
            Some(only) if plans.is_empty() => only,
            Some(last) => {
                plans.push(last);
                Plan::union(plans)
            }
            None => Plan::values(Vec::new(), Vec::new()),
        }
    }

    fn command(
        &mut self,
        plan: Plan,
        command: &SyntaxNode,
        rest: &[SyntaxNode],
        pipe: &mut Pipe,
    ) -> Plan {
        match command.kind() {
            K::WHERE_COMMAND => match command.children().next() {
                Some(condition) => {
                    self.choosing = true;
                    let condition = self.condition(&condition);
                    self.choosing = false;
                    plan.filter(condition)
                }
                None => self.boxed_stage(command, vec![plan], None),
            },
            K::EVAL_COMMAND => self.eval(plan, command),
            K::KEEP_COMMAND => self.keep_columns(plan, command),
            K::DROP_COMMAND => self.drop_columns(plan, command),
            K::RENAME_COMMAND => self.rename(plan, command),
            K::SORT_COMMAND => self.sort(plan, command, rest, pipe),
            K::LIMIT_COMMAND => self.limit(plan, command, pipe),
            K::STATS_COMMAND | K::INLINE_STATS_COMMAND => {
                self.carried.clear();
                pipe.order.clear();
                let inline = command.kind() == K::INLINE_STATS_COMMAND;
                let again = plan.again();
                let made = if inline {
                    self.inline_stats(plan, command)
                } else {
                    self.stats(plan, command)
                };
                if !inline {
                    let alone = !has(command, K::BY_KW);
                    pipe.most = alone.then_some(1).or(pipe.most.filter(|_| false));
                }
                made.unwrap_or_else(|| {
                    self.env = Env {
                        open: true,
                        ..Env::default()
                    };
                    self.boxed_stage(command, vec![again], None)
                })
            }
            K::MV_EXPAND_COMMAND => {
                pipe.most = None;
                let column = command.children().next().and_then(|n| name(&n, self.text));
                let Some(column) = column else {
                    return self.boxed_stage(command, vec![plan], None);
                };
                let mut of = self.env.column(&column);
                let own = stored(&column);
                let plan = plan.expand(
                    vec![(of.stored.clone(), own.clone())],
                    DropKeep::Keep,
                    DropKeep::Keep,
                    Maps::One,
                );
                of.stored = own;
                of.one = true;
                self.env.columns.insert(column, of);
                plan
            }
            K::GROK_COMMAND | K::DISSECT_COMMAND => self.extract(plan, command),
            K::FORK_COMMAND => self.fork(plan, command, pipe),
            K::JOIN_COMMAND => {
                pipe.most = None;
                self.lookup(plan, command, rest)
            }
            K::DEDUP_COMMAND if !self.env.open => {
                let mut columns: Vec<_> = self.env.columns.values().collect();
                columns.sort_unstable_by(|a, b| a.stored.cmp(&b.stored));
                let keys = columns
                    .iter()
                    .map(|c| Term::field(&c.stored, None))
                    .collect();
                plan.keep(
                    Limit::by(From::Engine, 1),
                    Keys::by(keys, MissingKey::Same),
                    Order::default(),
                )
            }
            _ => self.other(plan, command, pipe),
        }
    }

    /// The commands that are boxes, with the columns each sets.
    fn other(&mut self, plan: Plan, command: &SyntaxNode, pipe: &mut Pipe) -> Plan {
        let under_target = |l: &Self, columns: &[&str]| {
            let target = command.children().next().and_then(|n| name(&n, l.text))?;
            Some(
                columns
                    .iter()
                    .map(|c| format!("{target}.{c}"))
                    .collect::<Vec<_>>(),
            )
        };
        let sets = match command.kind() {
            K::IP_LOCATION_COMMAND if !has_options(command) => under_target(self, PLACE),
            K::URI_PARTS_COMMAND => under_target(self, URI),
            K::REGISTERED_DOMAIN_COMMAND => under_target(self, DOMAIN),
            K::USER_AGENT_COMMAND if !has_options(command) => under_target(self, AGENT),
            K::COMPLETION_COMMAND => {
                let own = has(command, K::EQ);
                let target = command.children().next().and_then(|n| name(&n, self.text));
                match (own, target) {
                    (true, target) => target.map(|t| vec![t]),
                    (false, _) => Some(vec!["completion".to_owned()]),
                }
            }
            K::ENRICH_COMMAND => {
                let with: Vec<_> = inside(command)
                    .into_iter()
                    .filter(|n| n.kind() == K::ENRICH_WITH_CLAUSE)
                    .collect();
                if with.is_empty() {
                    None
                } else {
                    with.iter()
                        .map(|clause| name(&clause.children().next()?, self.text))
                        .collect()
                }
            }
            K::CHANGE_POINT_COMMAND if !has(command, K::AS_KW) => {
                Some(vec!["type".to_owned(), "pvalue".to_owned()])
            }
            K::SAMPLE_COMMAND | K::DEDUP_COMMAND => Some(Vec::new()),
            _ => None,
        };
        let each = matches!(
            command.kind(),
            K::IP_LOCATION_COMMAND
                | K::URI_PARTS_COMMAND
                | K::REGISTERED_DOMAIN_COMMAND
                | K::USER_AGENT_COMMAND
                | K::COMPLETION_COMMAND
                | K::ENRICH_COMMAND
                | K::CHANGE_POINT_COMMAND
        );
        if !each && !matches!(command.kind(), K::SAMPLE_COMMAND | K::DEDUP_COMMAND) {
            pipe.most = None;
            pipe.order.clear();
            self.carried.clear();
            self.env = Env {
                open: true,
                ..Env::default()
            };
        }
        self.boxed_stage(command, vec![plan], sets)
    }

    /// A stage as a box, with what its row says of it and the columns it sets.
    fn boxed_stage(
        &mut self,
        command: &SyntaxNode,
        inputs: Vec<Plan>,
        sets: Option<Vec<String>>,
    ) -> Plan {
        let called = called(command);
        let mut args = Vec::new();
        for part in expressions(command) {
            args.push(Argument::Of(match part.kind() {
                K::QUALIFIED_NAME | K::FUNCTION_CALL | K::PARENTHESIZED_EXPRESSION | K::STRING
                    if !is_target(command, &part) =>
                {
                    self.value(&part).term
                }
                _ => Term::text(&self.of(&part)),
            }));
        }
        let row = self.s.profile.row("command", &called);
        let name = called.to_ascii_uppercase();
        let of = match row.map(|row| &row.lowers) {
            Some(Lowers::Box(says)) => says.of(&name, args),
            _ => Boxed::new(&name, Why::Unsupported, args),
        };
        let rows = match command.kind() {
            K::SAMPLE_COMMAND | K::DEDUP_COMMAND => BoxRows::Some,
            K::IP_LOCATION_COMMAND
            | K::URI_PARTS_COMMAND
            | K::REGISTERED_DOMAIN_COMMAND
            | K::USER_AGENT_COMMAND
            | K::COMPLETION_COMMAND
            | K::ENRICH_COMMAND
            | K::CHANGE_POINT_COMMAND
            | K::DISSECT_COMMAND
            | K::GROK_COMMAND
            | K::KEEP_COMMAND
            | K::DROP_COMMAND => BoxRows::Each,
            _ => BoxRows::Any,
        };
        let place = self.s.place(at(command));
        let made = Plan::boxed(of, inputs, rows).at(place, self.s.via());
        let Some(sets) = sets else { return made };
        for name in &sets {
            let column = Column::made(name, Ty::Unknown, false);
            self.env.columns.insert(name.clone(), column);
        }
        made.sets(sets.iter().map(|name| stored(name)).collect())
    }

    fn eval(&mut self, plan: Plan, command: &SyntaxNode) -> Plan {
        let Some(fields) = self.assigned(command) else {
            return self.boxed_stage(command, vec![plan], None);
        };
        let place = self.s.place(at(command));
        let mut plan = plan;
        let mut batch: Vec<(String, Term)> = Vec::new();
        for (name, value) in fields {
            let value = self.value(&value);
            let mut read = Vec::new();
            read_by(value.term.draft(), &mut read);
            let own = stored(&name);
            // One map reads its input row, so what reads a new column is another.
            if batch
                .iter()
                .any(|(set, _)| *set == own || read.contains(set))
            {
                let set = std::mem::take(&mut batch);
                plan = plan.map(set).at(place, self.s.via());
                plan = self.s.eased(plan);
            }
            let column = Column::made(&name, value.ty, value.one);
            self.env.columns.insert(name, column);
            batch.push((own, value.term));
        }
        plan.map(batch)
    }

    /// Whether a name fits a pattern: the texts between its stars.
    fn fits(name: &str, pattern: &[String]) -> bool {
        let Some((first, pieces)) = pattern.split_first() else {
            return false;
        };
        let Some(mut rest) = name.strip_prefix(first.as_str()) else {
            return false;
        };
        let Some((last, pieces)) = pieces.split_last() else {
            return rest.is_empty();
        };
        for piece in pieces {
            match rest.split_once(piece.as_str()) {
                Some((_, after)) => rest = after,
                None => return false,
            }
        }
        rest.ends_with(last.as_str())
    }

    /// The names and the patterns a command lists, a pattern as the texts between its stars;
    /// `None` where one has a parameter.
    fn patterns(&self, command: &SyntaxNode) -> Option<(Vec<String>, Vec<Vec<String>>)> {
        let (mut names, mut patterns) = (Vec::new(), Vec::new());
        for node in inside(command) {
            let of = name(&node, self.text)?;
            let pieces = self.between_stars(&node);
            if pieces.len() > 1 {
                patterns.push(pieces);
            } else {
                names.push(of);
            }
        }
        Some((names, patterns))
    }

    /// The texts between the stars of a name pattern: a `*` in backquotes is a character.
    fn between_stars(&self, pattern: &SyntaxNode) -> Vec<String> {
        let mut pieces = Vec::new();
        let mut piece = String::new();
        let tokens = pattern
            .descendants_with_tokens()
            .filter_map(|of| of.into_token());
        for token in tokens {
            let text = token.text();
            match token.kind() {
                K::WHITESPACE | K::COMMENT => {}
                K::QUOTED_IDENT => {
                    let inner = text.get(1..text.len().saturating_sub(1));
                    piece.push_str(&inner.unwrap_or_default().replace("``", "`"));
                }
                _ => {
                    let mut parts = text.split('*');
                    piece.push_str(parts.next().unwrap_or_default());
                    for part in parts {
                        pieces.push(std::mem::replace(&mut piece, part.to_owned()));
                    }
                }
            }
        }
        pieces.push(piece);
        pieces
    }

    fn keep_columns(&mut self, plan: Plan, command: &SyntaxNode) -> Plan {
        let Some((mut names, patterns)) = self.patterns(command) else {
            return self.boxed_stage(command, vec![plan], None);
        };
        let seen: Vec<String> = self.env.columns.keys().cloned().collect();
        let clock = (self.env.clock && !self.env.columns.contains_key("@timestamp"))
            .then(|| "@timestamp".to_owned());
        for name in seen.into_iter().chain(clock) {
            if patterns.iter().any(|p| Self::fits(&name, p)) {
                names.push(name);
            }
        }
        names.sort_unstable();
        names.dedup();
        let every = patterns.iter().any(|p| p.iter().all(String::is_empty));
        let columns: Vec<(String, Column)> = names
            .into_iter()
            .map(|name| {
                let column = self.env.column(&name);
                (name, column)
            })
            .collect();
        let mut set = Vec::new();
        let mut keep: Vec<String> = Vec::new();
        for (name, column) in &columns {
            if column.stored == stored(name) {
                keep.push(column.stored.clone());
            } else {
                set.push((stored(name), Term::field(&column.stored, None)));
            }
        }
        let open = self.env.open && !patterns.is_empty();
        self.env.open = open;
        self.env.clock = false;
        self.env.columns = columns
            .into_iter()
            .map(|(name, column)| {
                let made = Column::made(&name, column.ty, column.one);
                (name, made)
            })
            .collect();
        if every && open {
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            return if plan_is_at(&plan) {
                plan.map(Vec::new())
            } else {
                plan
            };
        }
        keep.extend(self.carried.iter().cloned());
        let plan = plan.project(set, keep);
        if open {
            plan.with("keep_like", names_of(&like(&patterns)))
        } else {
            plan
        }
    }

    fn drop_columns(&mut self, plan: Plan, command: &SyntaxNode) -> Plan {
        let Some((names, patterns)) = self.patterns(command) else {
            return self.boxed_stage(command, vec![plan], None);
        };
        let gone = |name: &str| {
            names.iter().any(|n| n == name) || patterns.iter().any(|p| Self::fits(name, p))
        };
        if gone("@timestamp") {
            self.env.clock = false;
        }
        let mut drop: Vec<String> = names.iter().map(|n| stored(n)).collect();
        self.env.columns.retain(|name, column| {
            let gone = gone(name);
            if gone && column.stored == stored(name) && !drop.contains(&column.stored) {
                drop.push(column.stored.clone());
            }
            !gone
        });
        drop.sort_unstable();
        let plan = plan.without(drop);
        if self.env.open && !patterns.is_empty() {
            return plan.with("drop_like", names_of(&like(&patterns)));
        }
        plan
    }

    fn rename(&mut self, plan: Plan, command: &SyntaxNode) -> Plan {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut drop: Vec<String> = Vec::new();
        let mut now: Vec<(String, Column)> = Vec::new();
        for clause in inside(command) {
            let parts = inside(&clause);
            let as_first = has(&clause, K::AS_KW);
            let names: Option<Vec<String>> = parts.iter().map(|n| name(n, self.text)).collect();
            let Some([one, other]) = names.as_deref() else {
                return self.boxed_stage(command, vec![plan], None);
            };
            let (old, new) = if as_first { (one, other) } else { (other, one) };
            let from = now
                .iter()
                .position(|(name, _)| name == old)
                .map(|at| now.remove(at).1)
                .unwrap_or_else(|| self.env.column(old));
            drop.push(stored(old));
            if old == "@timestamp" {
                self.env.clock = false;
            }
            self.env.columns.remove(old);
            now.retain(|(name, _)| name != new);
            now.push((new.clone(), from));
        }
        for (name, from) in now {
            set.push((stored(&name), Term::field(&from.stored, None)));
            self.env
                .columns
                .insert(name.clone(), Column::made(&name, from.ty, from.one));
        }
        drop.retain(|name| set.iter().all(|(own, _)| own != name));
        drop.sort_unstable();
        drop.dedup();
        plan.map(set).with("drop", names_of(&drop))
    }

    fn sort(
        &mut self,
        plan: Plan,
        command: &SyntaxNode,
        rest: &[SyntaxNode],
        pipe: &mut Pipe,
    ) -> Plan {
        let next = rest.iter().find(|c| {
            matches!(
                c.kind(),
                K::LIMIT_COMMAND
                    | K::STATS_COMMAND
                    | K::INLINE_STATS_COMMAND
                    | K::SORT_COMMAND
                    | K::FORK_COMMAND
                    | K::JOIN_COMMAND
                    | K::MV_EXPAND_COMMAND
            )
        });
        let because = match next.map(SyntaxNode::kind) {
            Some(K::SORT_COMMAND) => Some("Another SORT follows before anything reads the order."),
            Some(K::STATS_COMMAND | K::INLINE_STATS_COMMAND) => {
                Some("An aggregation reads no order.")
            }
            Some(K::FORK_COMMAND | K::JOIN_COMMAND) => {
                Some("Nobody says that the next command keeps the order.")
            }
            None if pipe.most.is_some_and(|most| most <= self.last_cut) => {
                Some("It orders the rows a result shows, and cuts none.")
            }
            _ => None,
        };
        self.carried.clear();
        pipe.order.clear();
        if let Some(because) = because {
            self.s.leave_out(at(command), because);
            return plan;
        }
        let mut set = Vec::new();
        for key in inside(command) {
            let (mut dir, mut place) = (Dir::Asc, None);
            let mut by = key.clone();
            if key.kind() == K::ORDER_EXPRESSION {
                for part in key.children_with_tokens() {
                    match part.kind() {
                        K::DESC_KW => dir = Dir::Desc,
                        K::FIRST_KW => place = Some(Place::First),
                        K::LAST_KW => place = Some(Place::Last),
                        _ => {}
                    }
                }
                let Some(inner) = key.children().next() else {
                    continue;
                };
                by = inner;
            }
            let by = self.value(&by);
            let place = place.unwrap_or(if matches!(dir, Dir::Asc) {
                Place::Last
            } else {
                Place::First
            });
            self.named += 1;
            let name = format!("$sort.{}", self.named);
            let last = matches!(dir, Dir::Desc);
            let boxed = Term::boxed(pure("order of the field's type", vec![by.term.again()]));
            let term = match self.rank(&by) {
                Rank::Other if by.ty == Ty::Ip && by.one => {
                    // These come before every IPv4 address.
                    let own = format!("$sort.{}.low", self.named);
                    let low = Predicate::test(
                        by.term.again(),
                        Op::Cidr,
                        vec![Term::text("::/80")],
                        Truth::Unknown,
                    );
                    let number = |n| Term::constant(Constant::Int(n));
                    let there = Predicate::present(by.term.again());
                    let low = Term::choose(vec![(low, number(0)), (there, number(1))], None);
                    set.push((own.clone(), low));
                    self.carried.push(own.clone());
                    pipe.order.push((own, dir, place));
                    by.term
                }
                rank => rank.choose(end(by, last), boxed),
            };
            set.push((name.clone(), term));
            self.carried.push(name.clone());
            pipe.order.push((name, dir, place));
        }
        plan.map(set)
    }

    fn limit(&mut self, plan: Plan, command: &SyntaxNode, pipe: &mut Pipe) -> Plan {
        let mut parts = inside(command);
        if parts.is_empty() {
            return self.boxed_stage(command, vec![plan], None);
        }
        let count = self.value(&parts.remove(0));
        let Some(count) = count.int().and_then(|n| u32::try_from(n).ok()) else {
            let args = vec![Argument::Of(count.term)];
            let of = Boxed::new("LIMIT", Why::Unresolved, args);
            return Plan::boxed(of, vec![plan], BoxRows::Some).sets(Vec::new());
        };
        let keys: Vec<Val> = parts.iter().map(|n| self.value(n)).collect();
        if keys.is_empty() {
            pipe.at_most(count);
        }
        let keys = Keys::by(keys.into_iter().map(|k| k.term).collect(), MissingKey::Same);
        plan.keep(Limit::stated(count), keys, pipe.order())
    }

    /// The limit that ends every query: the rule's, or the engine's.
    fn cut(&mut self, plan: Plan, query: &SyntaxNode, pipe: &mut Pipe, context: Context) -> Plan {
        let limited = query
            .descendants()
            .any(|n| n.kind() == K::LIMIT_COMMAND && !has(&n, K::BY_KW));
        let (most, from) = match (context.limit, limited) {
            (Some(most), _) if most <= MOST_ROWS => (most, From::Rule),
            (Some(_), _) | (None, true) => (MOST_ROWS, From::Engine),
            (None, false) => (DEFAULT_ROWS, From::Default),
        };
        if pipe.most.is_some_and(|rows| rows <= most) {
            return plan;
        }
        plan.keep(Limit::by(from, most), Keys::None, pipe.order())
    }

    /// `GROK` and `DISSECT`.
    fn extract(&mut self, plan: Plan, command: &SyntaxNode) -> Plan {
        let parts = inside(command);
        let patterns: Option<Vec<String>> = parts
            .iter()
            .skip(1)
            .take_while(|n| n.kind() == K::STRING)
            .map(|n| self.string(n))
            .collect();
        let (Some(of), Some([pattern])) = (parts.first(), patterns.as_deref()) else {
            return self.boxed_stage(command, vec![plan], None);
        };
        if command.kind() == K::DISSECT_COMMAND {
            return self.boxed_stage(command, vec![plan], dissect_keys(pattern));
        }
        let Some(read) = grok(pattern) else {
            return self.boxed_stage(command, vec![plan], grok_names(pattern));
        };
        let of = self.value(of);
        let mut set = Vec::new();
        for group in read.groups {
            let found = Term::call("capture", vec![of.term.again()])
                .with("pattern", read.pattern.as_str())
                .with("dialect", Dialect::Oniguruma)
                .with("case", Case::Exact)
                .with("group", group.inner.as_str())
                .with("lists", "each");
            let as_number = |found: Term, each: Term| {
                let each = Term::call("list_map", vec![found])
                    .with("as", "v")
                    .with("do", each);
                if of.one {
                    Term::call("get", vec![each, Term::constant(Constant::Int(0))])
                } else {
                    each
                }
            };
            let (term, ty) = match group.to {
                None => (found, Ty::Text),
                Some("int") => {
                    let number = Term::call("cast", vec![Term::element("v")])
                        .with("to", "int")
                        .with("fraction", "missing");
                    let each = Term::choose(vec![(in_32_bits(&number), number)], None);
                    (as_number(found, each), Ty::Int)
                }
                // Of 32 bits, which a module has no number for.
                Some(_) => {
                    let each =
                        Term::boxed(pure("to a number of 32 bits", vec![Term::element("v")]));
                    (as_number(found, each), Ty::Double)
                }
            };
            let term = if of.one { term } else { stats_list(term, ty) };
            let column = Column::made(&group.column, ty, of.one);
            self.env.columns.insert(group.column.clone(), column);
            set.push((stored(&group.column), term));
        }
        plan.map(set)
    }

    fn fork(&mut self, plan: Plan, command: &SyntaxNode, pipe: &mut Pipe) -> Plan {
        self.carried.clear();
        pipe.order.clear();
        pipe.most = None;
        self.named += 1;
        let shared = self.s.plan(&format!("fork::{}", self.named), plan, true);
        let env = self.env.clone();
        let mut branches = Vec::new();
        for (n, branch) in inside(command).iter().enumerate() {
            self.env = env.clone();
            self.carried.clear();
            let commands = inside(branch);
            let made = self.pipeline(&commands, Some(shared.again()), &mut Pipe::default());
            let tag = Term::text(&format!("fork{}", n + 1));
            let made = made.map(vec![("_fork".to_owned(), tag)]);
            let mut after = std::mem::take(&mut self.env);
            after
                .columns
                .insert("_fork".to_owned(), Column::made("_fork", Ty::Text, true));
            branches.push((made, after));
        }
        self.carried.clear();
        self.united(branches)
    }

    /// `LOOKUP JOIN`.
    fn lookup(&mut self, plan: Plan, command: &SyntaxNode, rest: &[SyntaxNode]) -> Plan {
        let parts = inside(command);
        let on: Option<Vec<String>> = parts
            .iter()
            .skip(1)
            .filter(|n| n.kind() != K::JOIN_QUALIFIER)
            .map(|n| name(n, self.text).filter(|_| n.kind() == K::QUALIFIED_NAME))
            .collect();
        let lookup = has(command, K::LOOKUP_KW);
        // The columns a result shows must be known: those the later commands
        // name, up to one that lists all it gives.
        let shown = rest.iter().any(|c| {
            c.kind() == K::STATS_COMMAND
                || c.kind() == K::KEEP_COMMAND
                    && self
                        .patterns(c)
                        .is_some_and(|(_, patterns)| patterns.is_empty())
        });
        let (Some(on), Some(target), true, true) = (on, parts.first(), lookup, shown) else {
            self.env.open = true;
            self.env.ecs = false;
            for column in self.env.columns.values_mut() {
                column.ty = Ty::Unknown;
                column.one = false;
            }
            return self.boxed_stage(command, vec![plan], None);
        };
        let mut read: Vec<String> = rest
            .iter()
            .flat_map(SyntaxNode::descendants)
            .filter(|n| matches!(n.kind(), K::QUALIFIED_NAME | K::NAME_PATTERN))
            .filter_map(|n| name(&n, self.text))
            .filter(|n| !n.contains('*') && !on.contains(n))
            .collect();
        read.sort_unstable();
        read.dedup();
        let table = Plan::reference(
            &self.of(target),
            on.iter().chain(&read).map(|n| stored(n)).collect(),
        );
        self.named += 1;
        let own = |name: &str| format!("$lookup.{}.{name}", self.named);
        let set = on
            .iter()
            .chain(&read)
            .map(|name| (own(name), Term::field(&stored(name), None)))
            .collect();
        let table = table.project(set, Vec::new());
        let keys = on
            .iter()
            .map(|name| {
                let left = self.env.column(name).stored;
                (Term::field(&left, None), Term::field(&own(name), None))
            })
            .collect();
        let keys = Keys::By(
            keys,
            MissingKey::Alone.into(),
            Some(ListKey::Missing.into()),
        );
        let joined = Plan::join(JoinKind::Left, plan, table, keys)
            .clash(Clash::Left)
            .at(self.s.place(at(command)), self.s.via());
        let mut set = Vec::new();
        for name in &read {
            let left = self.env.column(name);
            let right = Term::field(&own(name), None);
            let why = self.unknown("lookup", Some(name));
            set.push((
                stored(name),
                Term::open(&why, right, Term::field(&left.stored, None)),
            ));
        }
        for name in read {
            let column = Column::made(&name, Ty::Unknown, false);
            self.env.columns.insert(name, column);
        }
        joined.map(set)
    }
}

/// The name of a command in the catalogue.
fn called(command: &SyntaxNode) -> String {
    if command.kind() == K::INLINE_STATS_COMMAND {
        return "inline stats".to_owned();
    }
    if command.kind() == K::JOIN_COMMAND {
        let kind = command
            .children_with_tokens()
            .next()
            .map(|t| t.to_string().to_ascii_lowercase());
        return format!("{} join", kind.unwrap_or_default());
    }
    command
        .children_with_tokens()
        .next()
        .map(|t| t.to_string().to_ascii_lowercase())
        .unwrap_or_default()
}

/// Whether a node is the name a command gives its answer, and no value it reads.
fn is_target(command: &SyntaxNode, part: &SyntaxNode) -> bool {
    has(command, K::EQ) && command.children().next().as_ref() == Some(part)
}

fn has_options(command: &SyntaxNode) -> bool {
    command.children().any(|n| n.kind() == K::NAMED_PARAMETERS)
}

/// The patterns of names as a module writes them.
fn like(patterns: &[Vec<String>]) -> Vec<String> {
    let mut like: Vec<String> = patterns.iter().map(|p| stored(&p.join("*"))).collect();
    like.sort_unstable();
    like.dedup();
    like
}

fn names_of(of: &[String]) -> crate::form::Json {
    crate::form::list(of.iter().map(|n| crate::form::text(n)).collect())
}

fn plan_is_at(plan: &Plan) -> bool {
    under(plan.draft(), "at").is_some()
}

fn stats_list(of: Term, ty: Ty) -> Term {
    expr::some_of_it(of, ty).term
}
