//! `STATS` and `INLINE STATS`.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees; `crate::seal` checks what
//! comes out

use opentide_esql::reading::name;
use opentide_esql::{SyntaxKind as K, SyntaxNode};

use super::expr::{Aggs, Column, Env, Lower, Rank, at, inside, plainly, read_by, some_of_it};
use super::value::{Ty, Val, stored};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Frame, Keys, Op, Order, Plan, Predicate, Term, Why,
    copy, int,
};
use crate::words::{
    Dir, Elements, ListKey, Method, MissingKey, OfOne, OnEmpty, Over, Place, Truth,
};

/// How close `COUNT_DISTINCT` is where the query does not say.
const PRECISION: i64 = 3000;

/// A named expression, before it is read.
struct Asked {
    name: String,
    value: SyntaxNode,
    only: Option<SyntaxNode>,
}

/// What a `STATS` gives: its keys, its aggregates, and what is computed of both.
struct Grouped {
    /// The keys that are columns of the rows first, because an aggregate reads
    /// one under the name of a key.
    first: Vec<(String, Term)>,
    keys: Vec<(String, Val)>,
    aggs: Vec<Aggregate>,
    outputs: Vec<(String, Val)>,
}

/// Why a field of `STATS` whose name another one takes is left out.
const REPLACED: &str = "another field of the same name is the column";

impl Lower<'_> {
    /// A field of `EVAL`, `STATS` or `BY`: its name, value and condition.
    fn asked(&self, field: &SyntaxNode) -> Option<Asked> {
        let (mut names, mut value, mut only) = (None, None, None);
        let mut after = K::EQ;
        let assigned = field.children_with_tokens().any(|t| t.kind() == K::EQ);
        if matches!(
            field.kind(),
            K::AGGREGATE_FIELD | K::FIELD_ASSIGNMENT_OR_EXPRESSION
        ) {
            for part in field.children_with_tokens() {
                let Some(part) = part.as_node() else {
                    if part.kind() == K::WHERE_KW {
                        after = K::WHERE_KW;
                    }
                    continue;
                };
                if after == K::WHERE_KW {
                    only.get_or_insert_with(|| part.clone());
                } else if assigned && names.is_none() {
                    names = Some(part.clone());
                } else {
                    value.get_or_insert_with(|| part.clone());
                }
            }
        } else {
            value = Some(field.clone());
        }
        let value = value?;
        let name = match names {
            Some(node) => name(&node, self.text)?,
            // A column keeps its name, and anything else has the text of the
            // whole field, its condition too.
            None => name(&value, self.text)
                .filter(|_| value.kind() == K::QUALIFIED_NAME && only.is_none())
                .unwrap_or_else(|| self.of(field)),
        };
        Some(Asked { name, value, only })
    }

    /// The name and the value of each field of an `EVAL` or a `ROW`.
    pub fn assigned(&self, command: &SyntaxNode) -> Option<Vec<(String, SyntaxNode)>> {
        fields(command, false)
            .iter()
            .map(|field| self.asked(field).map(|a| (a.name, a.value)))
            .collect()
    }

    /// A field of `STATS` with a condition that no aggregate of it reads.
    fn unfiltered(
        &mut self,
        value: &mut Val,
        only: Predicate,
        field: &SyntaxNode,
        of: &SyntaxNode,
        filter: &SyntaxNode,
    ) {
        if of.kind() == K::FUNCTION_CALL && value.literal() {
            // Measured: `MAX(5) WHERE n > 1000` is 5 where no row passes.
            self.s.leave_out(
                at(filter),
                "an aggregate of a constant is worked out before the filter reads a row",
            );
            return;
        }
        // Elasticsearch has no such thing, and what it would give is not said.
        let args = vec![
            Argument::Of(value.term.again()),
            Argument::Of(Term::bool(only)),
        ];
        let of = Boxed::new("WHERE", Why::Unsupported, args);
        let place = self.s.place(at(field));
        value.term = Term::boxed(of).at(place, self.s.via());
        value.ty = Ty::Unknown;
    }

    /// Its keys, aggregates and outputs; `None` where a part does not read.
    fn grouped(&mut self, command: &SyntaxNode) -> Option<Grouped> {
        let mut keys: Vec<(String, Val)> = Vec::new();
        let mut repeated = Vec::new();
        for field in fields(command, true) {
            let asked = self.asked(&field)?;
            let value = self.value(&asked.value);
            let column = Column::made(&asked.name, value.ty, true);
            repeated.push((plainly(&self.of(&asked.value)), column));
            if keys.iter().any(|(name, _)| *name == asked.name) {
                for earlier in fields(command, true) {
                    if earlier == field {
                        break;
                    }
                    if self.asked(&earlier).is_some_and(|a| a.name == asked.name) {
                        self.s.leave_out(at(&earlier), REPLACED);
                    }
                }
            }
            keys.retain(|(name, _)| *name != asked.name);
            keys.push((asked.name, value));
        }
        let mut around = Env::default();
        for (name, key) in &keys {
            let column = Column::made(name, key.ty, true);
            around.columns.insert(name.clone(), column);
            if is_computed(name, key) {
                // The aggregates read the key, and not a column it hides.
                let column = Column::made(name, key.ty, key.one);
                self.env.columns.insert(name.clone(), column);
            }
        }
        let env = std::mem::replace(&mut self.env, around);
        self.aggs = Some(Box::new(Aggs {
            made: Vec::new(),
            env,
            only: None,
            keys: repeated,
        }));
        let mut outputs: Vec<(String, Val)> = Vec::new();
        let mut whole = true;
        for field in fields(command, false) {
            let Some(asked) = self.asked(&field) else {
                whole = false;
                break;
            };
            let filter = asked.only.clone();
            let only = asked
                .only
                .map(|only| self.with_rows(|l| l.condition(&only)));
            let kept = only.as_ref().map(Predicate::again);
            if let Some(aggs) = &mut self.aggs {
                aggs.only = only;
            }
            let before = self.aggs.as_ref().map_or(0, |aggs| aggs.made.len());
            let mut value = self.value(&asked.value);
            let after = self.aggs.as_ref().map_or(0, |aggs| aggs.made.len());
            if let Some((only, filter)) = kept.zip(filter).filter(|_| before == after) {
                self.unfiltered(&mut value, only, &field, &asked.value, &filter);
            }
            if outputs.iter().any(|(name, _)| *name == asked.name) {
                for earlier in fields(command, false) {
                    if earlier == field {
                        break;
                    }
                    if self.asked(&earlier).is_some_and(|a| a.name == asked.name) {
                        self.s.leave_out(at(&earlier), REPLACED);
                    }
                }
            }
            outputs.retain(|(name, _)| *name != asked.name);
            if keys.iter().any(|(name, _)| *name == asked.name) {
                // The column is the key's.
                self.s.leave_out(at(&field), REPLACED);
            } else {
                outputs.push((asked.name, value));
            }
        }
        let aggs = self.aggs.take()?;
        self.env = aggs.env;
        let mut read = Vec::new();
        for agg in &aggs.made {
            read_by(agg.draft(), &mut read);
        }
        let mut first: Vec<(String, Term)> = keys
            .iter()
            .filter(|(name, key)| is_computed(name, key))
            .map(|(name, key)| (stored(name), key.term.again()))
            .collect();
        if first.iter().all(|(name, _)| !read.contains(name)) {
            first.clear();
        }
        whole.then_some(Grouped {
            first,
            keys,
            aggs: aggs.made,
            outputs,
        })
    }

    /// Reads something over the rows that a `STATS` reads.
    fn with_rows<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let Some(mut aggs) = self.aggs.take() else {
            return read(self);
        };
        std::mem::swap(&mut self.env, &mut aggs.env);
        let of = read(self);
        std::mem::swap(&mut self.env, &mut aggs.env);
        self.aggs = Some(aggs);
        of
    }

    /// One more aggregate; the term that reads it.
    fn made(&mut self, agg: Agg, how: impl FnOnce(Aggregate) -> Aggregate) -> Term {
        self.named += 1;
        let name = format!("$agg.{}", self.named);
        let mut of = how(Aggregate::new(&name, agg));
        if let Some(aggs) = &mut self.aggs {
            if let Some(only) = &aggs.only {
                // A condition of its own is read beside the query's.
                of = match crate::form::under(of.draft(), "where").map(copy) {
                    Some(own) => {
                        let both = vec![only.again(), Predicate::from_json(own)];
                        of.only(Predicate::all(both))
                    }
                    None => of.only(only.again()),
                };
            }
            aggs.made.push(of);
        }
        Term::field(&name, None)
    }

    /// A call of an aggregate function.
    #[expect(clippy::too_many_lines, reason = "one arm for each row")]
    pub fn aggregated(&mut self, function: &str, args: &[SyntaxNode], node: &SyntaxNode) -> Val {
        let place = self.s.place(at(node));
        let via = self.s.via().to_vec();
        let here = |of: Aggregate| of.at(place, &via);
        let each = |of: Aggregate| of.with("elements", "each").at(place, &via);
        // An argument that nothing below reads is not dropped: the call is a box.
        let takes = match function {
            "count_distinct" | "percentile" | "weighted_avg" | "first" | "last" => 2,
            "top" => 3,
            "count" | "sum" | "avg" | "min" | "max" | "values" | "median" | "std_dev"
            | "variance" | "present" | "absent" => 1,
            _ => usize::MAX,
        };
        if args.len() > takes {
            return self.collected(function, args);
        }
        let first = args.first().filter(|n| n.kind() != K::STAR);
        let of = first.map(|n| self.with_rows(|l| l.value(n)));
        let Some(of) = of else {
            if function == "count" {
                return Val::one(self.made(Agg::Rows, here), Ty::Long);
            }
            return self.collected(function, args);
        };
        let ty = of.ty;
        let term = of.term.again();
        // The shortcut reads the first argument only.
        let rest_written =
            (args.iter().skip(1)).all(|n| matches!(n.kind(), K::NUMBER | K::STRING | K::BOOLEAN));
        if of.literal() && ty != Ty::Null {
            // What an aggregate gives of a constant is not what it gives of a
            // column with that value: `FIRST(5, x)` is null.
            let made = rest_written.then(|| self.of_constant(function, &of, here));
            return made
                .flatten()
                .unwrap_or_else(|| self.collected(function, args));
        }
        // `COUNT` of a vector counts rows, and `SUM` adds them place by place.
        // Of a summary each counts what the value stands for. No aggregate of
        // the MIR does either.
        if matches!(ty, Ty::Vector | Ty::Summary)
            && !matches!(
                function,
                "first" | "last" | "earliest" | "latest" | "present" | "absent"
            )
        {
            return self.collected(function, args);
        }
        let rank = self.rank(&of);
        match function {
            "count" => Val::one(self.made(Agg::Count(term), each), Ty::Long),
            "count_distinct" => {
                let precision = match args.get(1) {
                    Some(n) => self.value(n).int(),
                    None => Some(PRECISION),
                };
                if precision.is_none() {
                    return self.collected(function, args);
                }
                let says = precision.map(|n| ("close_up_to", int(n)));
                let how = |of: Aggregate| each(of).estimate(says);
                Val::one(self.made(Agg::Distinct(term), how), Ty::Long)
            }
            "sum" => {
                let ty = if ty == Ty::Int { Ty::Long } else { ty };
                Val::one(self.made(Agg::Sum(term), each), ty)
            }
            "avg" => Val::one(self.made(Agg::Avg(term), each), Ty::Double),
            "min" | "max" if !matches!(rank, Rank::Other) => {
                let agg = if function == "min" {
                    Agg::Min(term)
                } else {
                    Agg::Max(term)
                };
                let plain = self.made(agg, each);
                Val::one(self.or_by_rank(plain, &rank, function, args), ty)
            }
            "values" => Val {
                term: self.made(Agg::Set(term), |of| each(of).with("empty", "missing")),
                ty,
                one: false,
            },
            "top" => {
                let count = args.get(1).and_then(|n| self.value(n).int());
                let count = count.and_then(|n| u32::try_from(n).ok());
                let order = match args.get(2) {
                    None => Some("asc".to_owned()),
                    Some(n) => self.string(n).map(|s| s.to_ascii_lowercase()),
                };
                let dir = match order.as_deref() {
                    Some("asc") => Dir::Asc,
                    Some("desc") => Dir::Desc,
                    _ => return self.collected(function, args),
                };
                let (Some(count), None, false) = (count, args.get(3), matches!(rank, Rank::Other))
                else {
                    return self.collected(function, args);
                };
                let by = Order(vec![(
                    Term::element("value"),
                    dir.into(),
                    Place::Last.into(),
                )]);
                let how = |of: Aggregate| {
                    each(of)
                        .with("max", count)
                        .with("order", by)
                        .with("empty", "missing")
                };
                let plain = self.made(Agg::List(term), how);
                Val {
                    term: self.or_by_rank(plain, &rank, function, args),
                    ty,
                    one: count == 1,
                }
            }
            "median" | "percentile" => {
                let p = match args.get(1) {
                    None => Some(int(50)),
                    Some(n) => {
                        let p = self.value(n);
                        p.number()
                            .filter(|p| (0.0..=100.0).contains(p))
                            .and_then(|_| p.term.as_constant().map(|(json, _)| copy(json)))
                    }
                };
                let Some(p) = p else {
                    return self.collected(function, args);
                };
                let agg = Agg::Percentile(term, p, Method::Linear.into());
                Val::one(self.made(agg, |of| each(of).estimate(None)), Ty::Double)
            }
            "std_dev" => {
                let agg = Agg::Stdev(term, Over::Population, OfOne::Zero);
                Val::one(self.made(agg, each), Ty::Double)
            }
            "variance" => {
                let agg = Agg::Variance(term, Over::Population, OfOne::Zero);
                Val::one(self.made(agg, each), Ty::Double)
            }
            "present" | "absent" => {
                let count = self.made(Agg::Count(term), each);
                let zero = vec![Term::constant(Constant::Int(0))];
                let op = if function == "present" {
                    Op::Gt
                } else {
                    Op::Eq(None)
                };
                let of = Predicate::test(count, op, zero, Truth::False);
                Val::one(Term::bool(of), Ty::Bool)
            }
            // They leave out what the condition says, against the engine's pages.
            "earliest" | "latest" if self.aggs.as_ref().is_some_and(|a| a.only.is_some()) => {
                self.collected(function, args)
            }
            "first" | "last" | "earliest" | "latest" => {
                let by = match (function, args.get(1)) {
                    // Measured: `FIRST(x, -n)` gives what `FIRST(x, n)` does, so
                    // what an expression sorts by is not known.
                    ("first" | "last", Some(n)) if !is_name_or_constant(n) => {
                        return self.collected(function, args);
                    }
                    ("first" | "last", Some(n)) => self.with_rows(|l| l.value(n)),
                    ("earliest" | "latest", None) => self.with_rows(|l| {
                        let column = l.env.column("@timestamp");
                        Val {
                            term: Term::field(&column.stored, None),
                            ty: column.ty,
                            one: column.one,
                        }
                    }),
                    _ => return self.collected(function, args),
                };
                let newest = matches!(function, "last" | "latest");
                let by = end(by, newest);
                // A row without `by` is read only where no row has one: it
                // stands at the end that is not taken.
                let missing = if newest { Place::First } else { Place::Last };
                let order = Order(vec![(by, Dir::Asc.into(), missing.into())]);
                let agg = if newest {
                    Agg::Last(term, order.into())
                } else {
                    Agg::First(term, order.into())
                };
                let how = |of: Aggregate| here(of).with("skip_missing", false);
                Val {
                    term: self.made(agg, how),
                    ty,
                    one: of.one,
                }
            }
            "weighted_avg" => {
                let Some(weight) = args.get(1) else {
                    return self.collected(function, args);
                };
                let weight = self.with_rows(|l| l.value(weight)).term;
                let product = Term::call("multiply", vec![term, weight.again()]);
                let above = self.made(Agg::Sum(product), here);
                let below = self.made(Agg::Sum(weight), each);
                let of = Term::call("divide", vec![above, below]).with("result", "real");
                Val::one(of, Ty::Double)
            }
            _ => self.collected(function, args),
        }
    }

    /// An aggregate by the values' own order, or, where the field may be an
    /// address or a version, a box.
    fn or_by_rank(
        &mut self,
        plain: Term,
        rank: &Rank,
        function: &str,
        args: &[SyntaxNode],
    ) -> Term {
        if matches!(rank, Rank::Own) {
            return plain;
        }
        let boxed = self.collected(function, args).term;
        rank.choose(plain, boxed)
    }

    /// An aggregate of a constant, which the engine works out before it reads a
    /// row: it is the same over no rows. `None` where it is no such.
    fn of_constant(
        &mut self,
        function: &str,
        of: &Val,
        here: impl FnOnce(Aggregate) -> Aggregate,
    ) -> Option<Val> {
        if matches!(of.term.as_constant()?.0.kind, opentide_mir::Kind::List(_)) {
            return None;
        }
        let real = || Term::call("cast", vec![of.term.again()]).with("to", "real");
        Some(match function {
            "count" => Val::one(self.made(Agg::Rows, here), Ty::Long),
            "count_distinct" => Val::one(Term::constant(Constant::Int(1)), Ty::Long),
            "sum" => {
                let rows = self.made(Agg::Rows, here);
                let ty = if of.ty == Ty::Int { Ty::Long } else { of.ty };
                Val::one(Term::call("multiply", vec![rows, of.term.again()]), ty)
            }
            "min" | "max" => of.again(),
            "avg" | "median" | "percentile" => Val::one(real(), Ty::Double),
            _ => return None,
        })
    }

    /// An aggregate the MIR does not have: a box over the values of its
    /// arguments, collected.
    fn collected(&mut self, function: &str, args: &[SyntaxNode]) -> Val {
        let mut of = Vec::new();
        for arg in args {
            if matches!(arg.kind(), K::MAP_EXPRESSION | K::STAR) {
                of.push(Argument::Of(Term::text(&self.of(arg))));
                continue;
            }
            let value = self.with_rows(|l| l.value(arg));
            of.push(Argument::Of(if value.literal() {
                value.term
            } else {
                let place = self.s.place(at(arg));
                // Each value of a list is one, but a vector is one as a whole.
                let whole = value.ty == Ty::Vector;
                let how = |of: Aggregate| {
                    let of = if whole {
                        of
                    } else {
                        of.with("elements", "each")
                    };
                    of.at(place, &[])
                };
                self.made(Agg::List(value.term), how)
            }));
        }
        let of = Boxed::new(&function.to_ascii_uppercase(), Why::Unsupported, of);
        Val {
            term: Term::boxed(of),
            ty: Ty::Unknown,
            one: false,
        }
    }

    /// `STATS`.
    pub fn stats(&mut self, plan: Plan, command: &SyntaxNode) -> Option<Plan> {
        if self.env.series {
            return None;
        }
        let mut of = self.grouped(command)?;
        let place = self.s.place(at(command));
        let via = self.s.via().to_vec();
        let plan = if of.first.is_empty() {
            plan
        } else {
            for (name, key) in &mut of.keys {
                key.term = Term::field(&stored(name), None);
            }
            plan.map(std::mem::take(&mut of.first)).at(place, &via)
        };
        let mut env = Env::default();
        for (name, value) in &of.keys {
            let column = Column::made(name, value.ty, true);
            env.columns.insert(name.clone(), column);
        }
        for (name, value) in &of.outputs {
            let column = Column::made(name, value.ty, value.one);
            env.columns.insert(name.clone(), column);
        }
        let lists = of.keys.iter().any(|(_, key)| !key.one);
        let names: Vec<String> = of.keys.iter().map(|(name, _)| stored(name)).collect();
        let keys = keyed(
            of.keys
                .into_iter()
                .map(|(name, key)| (stored(&name), key.term))
                .collect(),
            lists,
        );
        let input = self.s.eased(plan);
        let grouped = match direct(of.aggs, &of.outputs) {
            Ok(aggs) => input.group(keys, aggs, OnEmpty::Row).at(place, &via),
            Err(aggs) => {
                let set = of
                    .outputs
                    .into_iter()
                    .map(|(name, value)| (stored(&name), value.term))
                    .collect();
                input
                    .group(keys, aggs, OnEmpty::Row)
                    .at(place, &via)
                    .project(set, names)
                    .at(place, &via)
            }
        };
        self.env = env;
        Some(grouped)
    }

    /// `INLINE STATS`.
    pub fn inline_stats(&mut self, plan: Plan, command: &SyntaxNode) -> Option<Plan> {
        if self.env.series {
            return None;
        }
        let of = self.grouped(command)?;
        if of.aggs.is_empty() {
            return None;
        }
        let place = self.s.place(at(command));
        let via = self.s.via().to_vec();
        // A key that is an expression is a column of the rows too.
        let mut set = Vec::new();
        for (name, key) in &of.keys {
            if is_computed(name, key) {
                set.push((stored(name), key.term.again()));
            }
        }
        let computed = |name: &str| Term::field(&stored(name), None);
        let plan = if set.is_empty() {
            plan
        } else {
            plan.map(set).at(place, &via)
        };
        for (name, key) in &of.keys {
            let column = Column::made(name, key.ty, key.one);
            self.env.columns.insert(name.clone(), column);
        }
        let one = of.keys.iter().all(|(_, key)| key.one);
        let plan = if one {
            let keys = of.keys.iter().map(|(name, _)| computed(name)).collect();
            let keys = Keys::by(keys, MissingKey::Same);
            let mut set = Vec::new();
            for (name, value) in of.outputs {
                self.env
                    .columns
                    .insert(name.clone(), Column::made(&name, value.ty, value.one));
                set.push((stored(&name), value.term));
            }
            plan.window(keys, Order::default(), Frame::All, of.aggs)
                .at(place, &via)
                .map(set)
                .at(place, &via)
        } else {
            self.named += 1;
            let n = self.named;
            let rows = self.s.plan(&format!("rows::{n}"), plan, true);
            let (mut keys, mut meets, mut params) = (Vec::new(), Vec::new(), Vec::new());
            for (i, (name, _)) in of.keys.iter().enumerate() {
                let (key, param) = (format!("$key.{i}"), format!("key{i}"));
                let same = Predicate::test(
                    Term::field(&key, None),
                    Op::Eq(None),
                    vec![Term::param(&param)],
                    Truth::False,
                );
                meets.push(same.both_missing(Truth::True));
                keys.push((key, computed(name)));
                params.push((param, computed(name)));
            }
            let mut set = Vec::new();
            let mut lists = Vec::new();
            for (name, value) in of.outputs {
                self.env
                    .columns
                    .insert(name.clone(), Column::made(&name, value.ty, false));
                let list = Agg::List(Term::field(&stored(&name), None));
                lists.push(
                    Aggregate::new(&stored(&name), list)
                        .with("elements", "each")
                        .with("empty", "missing"),
                );
                set.push((stored(&name), value.term));
            }
            let names = keys.iter().map(|(name, _)| name.clone()).collect();
            let groups = rows
                .again()
                .group(keyed(keys, true), of.aggs, OnEmpty::None)
                .at(place, &via)
                .project(set, names);
            let groups = self.s.plan(&format!("groups::{n}"), groups, true);
            let found = groups
                .filter(Predicate::all(meets))
                .group(Keys::None, lists, OnEmpty::Row);
            rows.apply(params, found, true).at(place, &via)
        };
        Some(plan)
    }

    /// `x IN (FROM …)`: whether a value is in the one column of another query.
    pub fn in_subquery(&mut self, left: Val, sub: &SyntaxNode) -> Predicate {
        let aggs = self.aggs.take();
        let env = std::mem::take(&mut self.env);
        let carried = std::mem::take(&mut self.carried);
        let plan = self.subquery(sub);
        let inner = std::mem::replace(&mut self.env, env);
        self.carried = carried;
        self.aggs = aggs;
        let mut columns = inner.columns.values();
        let (Some(column), None, false) = (columns.next(), columns.next(), inner.open) else {
            let of = Boxed::new("IN", Why::Unsupported, vec![Argument::Of(left.term)]);
            let place = self.s.place(at(sub));
            return Predicate::truth(Term::boxed(of).at(place, self.s.via()));
        };
        let read = || Term::field(&column.stored, None);
        self.named += 1;
        let missing = Predicate::not(Predicate::present(read()));
        let found = plan.group(
            Keys::None,
            vec![
                Aggregate::new("rows", Agg::Rows),
                Aggregate::new("nulls", Agg::Rows).only(missing),
                Aggregate::new("values", Agg::Set(read())).with("elements", "each"),
            ],
            OnEmpty::Row,
        );
        let found = self.s.plan(&format!("in::{}", self.named), found, true);
        let more = |column: &str| {
            let zero = vec![Term::constant(Constant::Int(0))];
            let of = Term::scalar(found.again(), column);
            Predicate::test(of, Op::Gt, zero, Truth::False)
        };
        // A list equals nothing here, and its elements must not be asked for.
        let left = if left.one {
            left.term
        } else {
            let size = Term::call("size", vec![left.term.again()]);
            let one = vec![Term::constant(Constant::Int(1))];
            let one = Predicate::test(size, Op::Eq(None), one, Truth::False);
            Term::choose(vec![(one, left.term)], None)
        };
        let values = Term::scalar(found.again(), "values");
        let is = Predicate::test(left, Op::Eq(None), vec![values], Truth::Unknown)
            .elements(Elements::Any);
        let unknown = Predicate::all(vec![more("nulls"), Predicate::literal(Truth::Unknown)]);
        Predicate::all(vec![more("rows"), Predicate::some_of(vec![is, unknown])])
    }
}

/// Whether a key is anything but a column under its own name.
fn is_computed(name: &str, key: &Val) -> bool {
    key.column() != Some(stored(name).as_str())
}

/// The least of the values of a sort key, or the greatest.
pub fn end(of: Val, greatest: bool) -> Term {
    if of.one {
        return of.term;
    }
    let at = Term::constant(Constant::Int(if greatest { -1 } else { 0 }));
    let sorted = some_of_it(Term::call("list_sort", vec![of.term]), of.ty).term;
    Term::call("get", vec![sorted, at])
}

fn keyed(keys: Vec<(String, Term)>, lists: bool) -> Keys<(String, Term)> {
    if keys.is_empty() {
        Keys::None
    } else {
        let lists = lists.then(|| ListKey::Each.into());
        Keys::By(keys, MissingKey::Same.into(), lists)
    }
}

fn is_name_or_constant(of: &SyntaxNode) -> bool {
    matches!(
        super::expr::bare(of).kind(),
        K::QUALIFIED_NAME | K::NUMBER | K::STRING | K::BOOLEAN | K::NULL
    )
}

/// The fields of a command: before `BY`, or after it.
fn fields(command: &SyntaxNode, keys: bool) -> Vec<SyntaxNode> {
    let mut by = false;
    let mut out = Vec::new();
    for part in command.children_with_tokens() {
        match part.as_node() {
            Some(node) if by == keys => out.push(node.clone()),
            Some(_) => {}
            None => by |= part.kind() == K::BY_KW,
        }
    }
    out
}

/// The aggregates under the names the query gives them, where each output is one
/// of them and nothing more.
fn direct(
    aggs: Vec<Aggregate>,
    outputs: &[(String, Val)],
) -> Result<Vec<Aggregate>, Vec<Aggregate>> {
    let columns: Vec<Option<&str>> = outputs.iter().map(|(_, value)| value.column()).collect();
    let mut names = Vec::new();
    for agg in &aggs {
        let own = match crate::form::under(agg.draft(), "name").map(|n| &n.kind) {
            Some(opentide_mir::Kind::Str(own)) => own.as_str(),
            _ => return Err(aggs),
        };
        let mut of = columns.iter().enumerate().filter(|(_, c)| **c == Some(own));
        match (of.next(), of.next()) {
            (Some((n, _)), None) => names.push(stored(&outputs[n].0)),
            _ => return Err(aggs),
        }
    }
    if names.len() != outputs.len() {
        return Err(aggs);
    }
    Ok(aggs
        .into_iter()
        .zip(names)
        .map(|(agg, name)| agg.with("name", name.as_str()))
        .collect())
}

/// The nodes of a command that are expressions, for a box.
pub fn expressions(command: &SyntaxNode) -> Vec<SyntaxNode> {
    inside(command)
        .into_iter()
        .filter(|n| !matches!(n.kind(), K::NAMED_PARAMETERS | K::MAP_EXPRESSION))
        .collect()
}
