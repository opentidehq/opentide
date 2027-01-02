//! What a part reads: a field, a data table's column or a stage's, as a column
//! of its input, where the query asks for it.
//!
//! Verus: proved in #5246

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading;
use opentide_yaral::reading::{Kind, Part};
#[cfg(verus_keep_ghost)]
use vstd::laws_cmp::obeys_cmp_concrete_eq;
use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::catalogue::{is_plain, zero_is_plain, zero_of_enum};
use super::compare::one_of_reference;
use super::fields::{self, Raw, Source, Zero};
#[cfg(verus_keep_ghost)]
use super::fields::{enum_as, keyed, open_repeats};
#[cfg(verus_keep_ghost)]
use super::fits::{
    carried_name, comes_from, fits, grows, has, input_from, input_grows, input_of, is_bound_of,
    lemma_same_input, lemma_same_located, lemma_same_plain, listing, located, names_itself,
    path_fits, plain, read_term, read_typing, source_root, stage_fits, stands_here, steps_at,
};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, From};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{
    column_value, field_value, looked, own_column, record, seen, steps_of, whole as meaning_whole,
};
#[cfg(verus_keep_ghost)]
use super::own::typed_as;
#[cfg(verus_keep_ghost)]
use super::spelled::{
    Said, all_said, below_root, ends_repeated, own_name, read_name, without_graph, written_as,
};
#[cfg(verus_keep_ghost)]
use super::variables::zero_typed;
use super::{Ctx, Lowering};
use crate::cast::count;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Duration, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
use crate::words::Fraction;

#[verus_verify]
impl Lowering<'_, '_> {
    /// A field read, or a data table's column.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            expr.is is Field || expr.is is Column ==> grows(*old(self), *final(self)),
            ctx != Ctx::Grouped ==> forall|q: Asked, w: World, s: Scope, path: reading::Path|
                #![trigger fits(*final(self), ctx, q, w, s), field_value(q, path)]
                expr.is == Kind::Field(path) && fits(*final(self), ctx, q, w, s) && reads_column(
                    *old(self),
                    path,
                    whole,
                    ctx,
                    q,
                ) ==> worth(
                    w,
                    r,
                    s,
                    if whole && ends_repeated(steps_at(*old(self), path)) {
                        listing(meaning_whole(q, path))
                    } else {
                        field_value(q, path)
                    },
                ),
            ctx != Ctx::Grouped ==> forall|q: Asked, w: World, s: Scope, table: String, name: String|
                #![trigger fits(*final(self), ctx, q, w, s), column_value(q, table@, name@)]
                expr.is == Kind::Column(table, name) && fits(*final(self), ctx, q, w, s)
                    && reads_table(*old(self), table@, ctx, q) ==> worth(
                    w,
                    r,
                    s,
                    column_value(q, table@, name@),
                ),
        decreases *expr, 2nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")
    )]
    pub(super) fn field(&mut self, expr: &Part, ctx: Ctx, whole: bool) -> Term {
        let at = expr.at;
        if matches!(ctx, Ctx::Grouped) {
            // A group has the fields that `match` names and no other, and one
            // value of each, not a list.
            if !whole {
                if let Kind::Field(path) = &expr.is {
                    if let Some(column) = self.grouped_by(path) {
                        return Term::field(column, None)
                            .at(self.session.place(at), self.session.via());
                    }
                }
            }
            return self.boxed_term(expr, "yaral.grouped_field", Why::Unsupported, ctx);
        }
        match self.locate(expr) {
            Some((input, path)) => {
                proof_decl! { let ghost was = *self; }
                let r = self.column(input, &path, whole, at, ctx);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope, p: reading::Path|
                        #![trigger fits(*self, ctx, q, w, s), field_value(q, p)]
                        expr.is == Kind::Field(p) && fits(*self, ctx, q, w, s) && reads_column(
                            was,
                            p,
                            whole,
                            ctx,
                            q,
                        ) implies worth(
                        w,
                        r,
                        s,
                        if whole && ends_repeated(steps_at(was, p)) {
                            listing(meaning_whole(q, p))
                        } else {
                            field_value(q, p)
                        },
                    ) by {
                        lemma_path_worth(was, *self, p, input as int, all_said(path.steps@), whole, ctx, q, w, s, r);
                    }
                    assert forall|q: Asked, w: World, s: Scope, table: String, name: String|
                        #![trigger fits(*self, ctx, q, w, s), column_value(q, table@, name@)]
                        expr.is == Kind::Column(table, name) && fits(*self, ctx, q, w, s)
                            && reads_table(was, table@, ctx, q) implies worth(
                        w,
                        r,
                        s,
                        column_value(q, table@, name@),
                    ) by {
                        lemma_table_worth(
                            was,
                            *self,
                            table@,
                            name@,
                            input as int,
                            path,
                            whole,
                            ctx,
                            q,
                            w,
                            s,
                            r,
                        );
                    }
                }
                r
            }
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// The input and the typed path a field expression reads.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            r matches Some((input, _)) ==> input < old(self).inputs@.len(),
            !(expr.is is Field || expr.is is Column) ==> r is None,
            expr.is matches Kind::Field(path) ==> match r {
                Some((input, typed)) => located(*old(self), path) == Some(
                    (input as int, all_said(typed.steps@)),
                ) && input < old(self).inputs@.len() && enum_as(
                    zero_of_enum(typed.zero),
                    read_typing(*old(self), path),
                    keyed(path.steps@),
                ) && (zero_is_plain(typed.zero) ==> is_plain(read_typing(*old(self), path)))
                    && typed.list == ends_repeated(all_said(typed.steps@)) && typed.open@.len() == typed.steps@.len() && (
                !keyed(path.steps@) ==> open_repeats(typed.open@, all_said(typed.steps@))),
                None => located(*old(self), path) is None,
            },
            expr.is matches Kind::Field(path) ==> path.of@.len() == 0 ==> (r matches Some((input, typed)) ==> typed_as(
                typed.steps@,
                typed.zero,
                typed.list,
                typed.timed,
                source_root(old(self).inputs@[input as int].source, path.steps@),
                below_root(path.steps@),
            )),
            expr.is matches Kind::Field(path) ==> (r matches Some((_, typed)) ==> zero_typed(
                *old(self),
                path,
                typed.zero,
            )),
            expr.is matches Kind::Column(table, name) ==> match r {
                Some((input, typed)) => input_of(*old(self), "%"@ + table@) == Some(input as int)
                    && input < old(self).inputs@.len() && all_said(typed.steps@) == seq![
                    Said::Field(name@, false),
                ] && !zero_of_enum(typed.zero) && !zero_is_plain(typed.zero),
                None => input_of(*old(self), "%"@ + table@) is None,
            },
    )]
    pub(super) fn locate(&mut self, expr: &Part) -> Option<(usize, fields::Path)> {
        match &expr.is {
            Kind::Field(path) => {
                // A key with an escape that no page has names no field.
                if !path.known {
                    return None;
                }
                let steps = path.steps.as_slice();
                if path.of.is_empty() {
                    proof! { reveal_strlit(""); assert(path.of@ =~= ""@); }
                    let input = self.input_named("")?;
                    let (root, raw) = fields::root_in(&self.inputs[input].source, steps);
                    proof! { lemma_keyed(path.steps@, raw@); }
                    let path = fields::walk(root, raw);
                    Some((input, path))
                } else {
                    let input = self.input_named(path.of.as_str())?;
                    let (root, raw) = fields::root_in(&self.inputs[input].source, steps);
                    proof! { lemma_keyed(path.steps@, raw@); }
                    proof_decl! { let ghost below = raw@; }
                    let raw = self.strip_graph(input, raw);
                    proof! {
                        if raw@ != below {
                            lemma_keyed(below, raw@);
                        }
                    }
                    let path = fields::walk(root, raw);
                    Some((input, path))
                }
            }
            Kind::Column(table, column) => {
                proof! { reveal_strlit("%"); }
                let mut name = "%".to_owned();
                name.push_str(table.as_str());
                let input = self.input_named(name.as_str())?;
                name.push('.');
                name.push_str(column.as_str());
                let step = fields::Step::Field {
                    name: column.clone(),
                    repeated: false,
                };
                let steps = vec![step];
                proof! { assert(all_said(steps@) =~= seq![Said::Field(column@, false)]); }
                Some((
                    input,
                    fields::Path {
                        steps,
                        zero: Zero::Open(name),
                        list: false,
                        open: vec![false],
                        timed: false,
                    },
                ))
            }
            _ => None,
        }
    }

    /// `graph.` is the source, not a field of the entity.
    #[verus_spec(r =>
        ensures
            r@ == without_graph(
                input < self.inputs@.len() && self.inputs@[input as int].source is Graph,
                raw@,
            ),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")
    )]
    pub(super) fn strip_graph<'r>(&self, input: usize, raw: &'r [Raw]) -> &'r [Raw] {
        let graph = input < self.inputs.len() && matches!(self.inputs[input].source, Source::Graph);
        if graph && raw.len() > 1 {
            if let Raw::Name(n) = &raw[0] {
                if n.as_str() == "graph" {
                    let below = slice_subrange(raw, 1, raw.len());
                    proof! { assert(below@ =~= raw@.skip(1)); }
                    return below;
                }
            }
        }
        raw
    }

    /// The column of a path of an input.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            plainly(r.formal()),
            input < old(self).inputs@.len() ==> {
                let source = old(self).inputs@[input as int].source;
                let steps = all_said(path.steps@);
                let written = written_as(steps);
                let now = final(self).inputs@[input as int];
                if names_itself(source) && own_name(written) is Some {
                    let (name, seconds) = own_name(written)->0;
                    !seconds && (ctx is Above ==> none_optional(*old(self), input as int)) ==> reads(
                        r,
                        read_term(*old(self), input as int, name, ctx),
                    )
                } else if source is Stage {
                    let bound = is_bound_of(*old(self), source, written);
                    let there = source matches Source::Stage(of) && old(self).stages.at(of@) matches Some(
                        stage,
                    ) && stage.columns.at(written) is Some;
                    there && !bound ==> reads(
                        r,
                        read_term(*old(self), input as int, written, ctx),
                    ) && has(now, written)
                } else {
                    let name = read_name(steps, whole);
                    reads(r, read_term(*old(self), input as int, name, ctx)) && has(now, name)
                }
            },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "each kind of source, with its proof")
    )]
    pub(super) fn column(
        &mut self,
        input: usize,
        path: &fields::Path,
        whole: bool,
        at: ByteSpan,
        ctx: Ctx,
    ) -> Term {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            assert(obeys_cmp_concrete_eq::<usize>()) by {
                reveal(vstd::laws_cmp::obeys_cmp_ord);
            }
        }
        let place = self.session.place(at);
        if input >= self.inputs.len() {
            return Term::constant(Constant::Missing).at(place, self.session.via());
        }
        // The event's own id and time are module columns. A detection's
        // `metadata` is a field of it, as any other.
        let own = matches!(self.inputs[input].source, Source::Events);
        let written = fields::written(path.steps.as_slice());
        if own {
            let special = if written.as_str() == "metadata.id" {
                Some(("$id", false))
            } else if written.as_str() == "metadata.event_timestamp" {
                Some(("$time", false))
            } else if written.as_str() == "metadata.event_timestamp.seconds" {
                Some(("$time", true))
            } else {
                None
            };
            if let Some((name, seconds)) = special {
                let mut column = self.named(input, name, ctx);
                proof_decl! { let ghost made = column; }
                column = column.at(place, self.session.via());
                proof! {
                    lemma_placed(column, made, read_term(*self, input as int, name@, ctx));
                }
                if seconds {
                    column = epoch_seconds(column).at(place, self.session.via());
                }
                // A field of an event that is not there reads as its zero.
                let zero = if !self.optional.contains(&input) || !matches!(ctx, Ctx::Above) {
                    None
                } else if seconds {
                    Some(Term::constant(Constant::Int(0)))
                } else if str_is(name, "$id") {
                    Some(Term::text(""))
                } else {
                    None
                };
                proof! {
                    broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                    assert(zero is Some ==> ctx is Above && !none_optional(*self, input as int));
                }
                return match zero {
                    Some(zero) => Term::call("coalesce", vec![column, zero.at(place, &[])])
                        .at(place, self.session.via()),
                    None => column,
                };
            }
        }
        let stage = match &self.inputs[input].source {
            Source::Stage(stage) => Some(stage.as_str().to_owned()),
            _ => None,
        };
        if let Some(stage) = stage {
            let bound = written.as_str() == "window_start" || written.as_str() == "window_end";
            let windowed = self.stage_window(&self.inputs[input]).is_some();
            // The page: a stage has its match and outcome variables, and its
            // window. One that groups by a path of two events has a column of
            // each, and the path alone names neither.
            let there = match self.stages.get(stage.as_str()) {
                Some(of) => of.columns.contains_key(written.as_str()),
                None => false,
            };
            if !(there || bound && windowed) {
                let what = vec![Argument::Of(Term::text(written.as_str()))];
                let of = Boxed::new("yaral.stage_field", Why::Unresolved, what);
                return Term::boxed(of).at(place, self.session.via());
            }
            proof_decl! { let ghost was = *self; }
            self.inputs[input].table.insert(written.as_str().to_owned());
            proof! { lemma_one_grew(was, *self, input as int); }
            let made = self.named(input, written.as_str(), ctx);
            let column = made.again().at(place, self.session.via());
            proof! { lemma_placed(column, made, read_term(was, input as int, written@, ctx)); }
            return if bound && windowed {
                // The page: whole seconds since the epoch.
                epoch_seconds(column).at(place, self.session.via())
            } else {
                column
            };
        }
        proof_decl! { let ghost was = *self; }
        // A reference has the columns the query reads.
        if matches!(self.inputs[input].source, Source::Graph | Source::Table(_)) {
            let column = one_of_reference(path);
            self.inputs[input].table.insert(column);
            if let Some(time) = path.time() {
                self.inputs[input].table.insert(time);
            }
            proof! { assert(self.inputs@ =~= was.inputs@.update(input as int, self.inputs@[input as int])); }
        }
        proof_decl! {
            let ghost carried = *self;
            let ghost before = was.inputs@[input as int];
        }
        proof! {
            let now = carried.inputs@[input as int];
            assert(now.var == before.var && now.shown == before.shown && now.source == before.source);
            assert(now.depths == before.depths);
            assert(!(before.source is Stage));
        }
        proof! { assert(self.inputs@[input as int].depths == was.inputs@[input as int].depths); }
        let name = self.inputs[input].read(self.profile, path, whole, place);
        proof! { assert(self.inputs@ =~= carried.inputs@.update(input as int, self.inputs@[input as int])); }
        proof! { assert(self.inputs@ =~= was.inputs@.update(input as int, self.inputs@[input as int])); }
        proof! {
            let now = self.inputs@[input as int];
            let then = carried.inputs@[input as int];
            assert(now.keeps(then));
            assert forall|column: Seq<char>| #[trigger] has(before, column) implies has(now, column) by {
                assert(before.sets(column));
                assert(then.sets(column)) by {
                    let (d, k) = choose|d: int, k: int|
                        0 <= d < before.depths@.len() && 0 <= k < before.depths@[d].0@.len()
                            && (#[trigger] before.depths@[d].0@[k]).0@ == column;
                    assert(then.depths@[d].0@[k].0@ == column);
                }
            }
            assert(input_grows(before, now));
            lemma_one_grew(was, *self, input as int);
        }
        let made = self.named(input, name.as_str(), ctx);
        let r = made.again().at(place, self.session.via());
        proof! { lemma_placed(r, made, read_term(was, input as int, name@, ctx)); }
        r
    }

    /// The column `name` of an input, where `ctx` reads it from.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            reads(r, read_term(*self, input as int, name@, ctx)),
    )]
    pub(super) fn named(&self, input: usize, name: &str, ctx: Ctx) -> Term {
        let prefixed = match ctx {
            Ctx::Below(_) => name.to_owned(),
            _ => self.carried(input, name),
        };
        let side = match ctx {
            Ctx::Where { right } => Some(if input == right { "right" } else { "left" }),
            _ => None,
        };
        Term::field(prefixed.as_str(), side)
    }

    /// What the column `name` of an input is named above the join, if there is
    /// one.
    #[verus_spec(r =>
        ensures
            r@ == carried_name(*self, input as int, name@),
    )]
    pub(super) fn carried(&self, input: usize, name: &str) -> String {
        if input < self.inputs.len() && self.inputs.len() > 1 && !begins_ph(name) {
            let mut out = self.inputs[input].shown.as_str().to_owned();
            out.push('.');
            out.push_str(name);
            proof! {
                reveal_strlit(".");
                assert(out@ =~= self.inputs@[input as int].shown@ + "."@ + name@);
            }
            out
        } else {
            name.to_owned()
        }
    }
}

/// Whether a column is a placeholder's.
#[verus_spec(r =>
    ensures
        r == "$ph."@.is_prefix_of(name@),
)]
pub(super) fn begins_ph(name: &str) -> bool {
    proof! { reveal_strlit("$ph."); }
    let r = name.unicode_len() >= 4
        && name.get_char(0) == '$'
        && name.get_char(1) == 'p'
        && name.get_char(2) == 'h'
        && name.get_char(3) == '.';
    proof! {
        if r {
            assert("$ph."@ =~= name@.subrange(0, 4));
        } else if "$ph."@.is_prefix_of(name@) {
            assert(name@.subrange(0, 4)[0] == name@[0]);
            assert(name@.subrange(0, 4)[1] == name@[1]);
            assert(name@.subrange(0, 4)[2] == name@[2]);
            assert(name@.subrange(0, 4)[3] == name@[3]);
        }
    }
    r
}

/// Whether a column is one of a window's.
#[verus_spec(r =>
    ensures
        r == super::above::of_window(name@),
)]
fn begins_window(name: &str) -> bool {
    proof! { reveal_strlit("$w"); }
    let r = name.unicode_len() >= 2 && name.get_char(0) == '$' && name.get_char(1) == 'w';
    proof! {
        if r {
            assert("$w"@ =~= name@.subrange(0, 2));
        } else if "$w"@.is_prefix_of(name@) {
            assert(name@.subrange(0, 2)[0] == name@[0]);
            assert(name@.subrange(0, 2)[1] == name@[1]);
        }
    }
    r
}

/// Whether no column that is set on an input has a name that the joined rows give a placeholder or
/// a window.
#[verus_spec(r =>
    ensures
        r && !(input.source is Stage) ==> forall|name: Text| #[trigger]
            has(*input, name) ==> !super::joint::of_placeholder(name) && !super::above::of_window(name),
)]
fn spares(input: &fields::Input) -> bool {
    let mut d = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= input.depths@.len(),
            forall|e: int, k: int| 0 <= e < d && 0 <= k < input.depths@[e].0@.len() ==> {
                let name = (#[trigger] input.depths@[e].0@[k]).0@;
                !super::joint::of_placeholder(name) && !super::above::of_window(name)
            },
        decreases input.depths@.len() - d,
    ))]
    while d < input.depths.len() {
        let sets = &input.depths[d].0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= sets@.len(),
                forall|j: int| 0 <= j < k ==> {
                    let name = (#[trigger] sets@[j]).0@;
                    !super::joint::of_placeholder(name) && !super::above::of_window(name)
                },
            decreases sets@.len() - k,
        ))]
        while k < sets.len() {
            let name = sets[k].0.as_str();
            if begins_ph(name) || begins_window(name) {
                return false;
            }
            k += 1;
        }
        d += 1;
    }
    true
}

/// The same of every input. The fields of a text never have such a name, which begins with a `$`:
/// it takes a query that was not read from one.
#[verus_spec(r =>
    ensures
        r ==> spares_names(inputs@),
)]
pub(super) fn spares_all(inputs: &[fields::Input]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            spares_names(inputs@.take(i as int)),
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        if !spares(&inputs[i]) {
            return false;
        }
        proof! {
            assert forall|k: int, name: Text| 0 <= k < i + 1 && !(inputs@[k].source is Stage)
                && #[trigger] has(inputs@[k], name) implies !super::joint::of_placeholder(name)
                && !super::above::of_window(name) by {
                if k < i {
                    assert(inputs@.take(i as int)[k] == inputs@[k]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(inputs@.take(i as int) =~= inputs@); }
    true
}

/// Whether two texts are the same.
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
fn str_is(a: &str, b: &str) -> bool {
    a == b
}

/// A time as whole seconds since the epoch, before which they are the ones below it.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
)]
pub(super) fn epoch_seconds(time: Term) -> Term {
    count(time, Duration::seconds(1), Fraction::Floor)
}

verus! {

/// Whether no column that is set on one of some inputs has the name of a column that the joined rows
/// give a placeholder or a window. Of a stage it says nothing, whose columns are not set here.
pub(super) open spec fn spares_names(inputs: Seq<fields::Input>) -> bool {
    forall|i: int, name: Text|
        0 <= i < inputs.len() && !(inputs[i].source is Stage) && #[trigger] has(inputs[i], name)
            ==> !super::joint::of_placeholder(name) && !super::above::of_window(name)
}

/// Whether a term of a draft is read as this one.
pub(super) open spec fn reads(of: Term, x: means::Term) -> bool {
    forall|y: means::Term| #[trigger] says_term(of.formal(), y) ==> y == x
}

/// Whether a term reads a column of an input that is no stage, which it has by now.
pub(super) open spec fn reads_column_of(
    was: Lowering,
    is: Lowering,
    of: Term,
    input: int,
    name: Text,
    ctx: Ctx,
) -> bool {
    &&& reads(of, read_term(was, input, name, ctx))
    &&& is.inputs@[input].sets(name)
}

/// A term at its place is read as the term.
pub(super) proof fn lemma_placed(placed: Term, of: Term, x: means::Term)
    requires
        dressed(placed.formal(), of.formal()),
        plainly(of.formal()),
        reads(of, x),
    ensures
        reads(placed, x),
{
    assert forall|y: means::Term| #[trigger] says_term(placed.formal(), y) implies y == x by {
        lemma_dressed_term(placed.formal(), of.formal(), y);
    }
}

/// A column more in one input is a lowering that has grown.
/// Steps behind the first have no key that all of them do not have.
proof fn lemma_keyed(all: Seq<Raw>, some: Seq<Raw>)
    requires
        some == all || (all.len() > 0 && some == all.skip(1)),
    ensures
        keyed(some) ==> keyed(all),
{
    if some != all && keyed(some) {
        let k = choose|k: int| 0 <= k < some.len() && (#[trigger] some[k]) is Key;
        assert(all[k + 1] is Key);
    }
}

pub(super) proof fn lemma_one_grew(was: Lowering, is: Lowering, input: int)
    requires
        0 <= input < was.inputs@.len(),
        is.inputs@ == was.inputs@.update(input, is.inputs@[input]),
        input_grows(was.inputs@[input], is.inputs@[input]),
        is.session.source() == was.session.source(),
        is.session.large() == was.session.large(),
        is.search == was.search,
        is.profile == was.profile,
        is.placeholders == was.placeholders,
        is.stages == was.stages,
        is.outcomes == was.outcomes,
        is.defined == was.defined,
        is.rows == was.rows,
        is.keys == was.keys,
        is.optional == was.optional,
        is.matched == was.matched,
        is.quantified == was.quantified,
        is.counts == was.counts,
    ensures
        grows(was, is),
{
}

/// Whether an input is one that a detection has to have an event of.
pub(super) open spec fn none_optional(l: Lowering, input: int) -> bool {
    btree_set_inv(&l.optional) && !l.optional@.contains(input as usize)
}

/// Whether the column of a path has what the meaning gives for it, `whole` as
/// one list. The path is a plain one (`fits::plain`): `fits` says nothing of the
/// others. A column that the source or a stage has is not read as a list, so
/// the path then ends in no repeated field. Where the
/// source names the column itself, this asks that the source is of events, the
/// path is `metadata.id` or `metadata.event_timestamp` by those names, the
/// event has the field, and the event is one that there has to be. A stage's
/// path is one of its columns, and no bound of its window.
pub(super) open spec fn reads_column(
    l: Lowering,
    path: reading::Path,
    whole: bool,
    ctx: Ctx,
    q: Asked,
) -> bool {
    plain(l, path) && (located(l, path) matches Some((i, steps)) && stands_here(l, ctx, q, i) && {
        let source = l.inputs@[i].source;
        let written = written_as(steps);
        if names_itself(source) && own_name(written) is Some {
            let (name, seconds) = own_name(written)->0;
            &&& !seconds
            &&& !(whole && ends_repeated(steps))
            &&& source is Events
            &&& own_column(From::Events, steps_of(path)) == Some(name)
            &&& !(looked(record(seen(q, path.of@)), name) is Missing)
            &&& ctx is Above ==> none_optional(l, i)
        } else if source is Stage {
            !(whole && ends_repeated(steps)) && !is_bound_of(l, source, written) && (
            source matches Source::Stage(of) && l.stages.at(of@) matches Some(stage)
                && stage.columns.at(written) is Some)
        } else {
            true
        }
    })
}

/// Whether the input of a table is a data table.
pub(super) open spec fn reads_table(l: Lowering, table: Text, ctx: Ctx, q: Asked) -> bool {
    input_of(l, "%"@ + table) matches Some(i) && stands_here(l, ctx, q, i)
        && l.inputs@[i].source is Table
}

/// The variable of the input that is found is the one asked for.
proof fn lemma_input_is(inputs: Seq<fields::Input>, variable: Text, from: int)
    ensures
        input_from(inputs, variable, from) matches Some(i) ==> 0 <= i < inputs.len()
            && inputs[i].var@ == variable,
    decreases inputs.len() - from,
{
    if 0 <= from < inputs.len() {
        lemma_input_is(inputs, variable, from + 1);
    }
}

/// The same of a data table's column.
proof fn lemma_table_worth(
    was: Lowering,
    is: Lowering,
    table: Text,
    name: Text,
    input: int,
    typed: fields::Path,
    whole: bool,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    r: Term,
)
    requires
        input_of(was, "%"@ + table) == Some(input),
        0 <= input < was.inputs@.len(),
        all_said(typed.steps@) == seq![Said::Field(name, false)],
        grows(was, is),
        fits(is, ctx, q, w, s),
        reads_table(was, table, ctx, q),
        ({
            let written = written_as(all_said(typed.steps@));
            let column = read_name(all_said(typed.steps@), whole);
            reads(r, read_term(was, input, column, ctx)) && has(is.inputs@[input], column)
        }),
    ensures
        worth(w, r, s, column_value(q, table, name)),
{
    let steps = all_said(typed.steps@);
    assert(steps.drop_last() =~= Seq::<Said>::empty());
    assert(written_as(steps.drop_last()) =~= Seq::<char>::empty());
    assert(written_as(steps) == name);
    assert(read_name(steps, whole) == name);
    assert(input_grows(was.inputs@[input], is.inputs@[input]));
    lemma_input_is(was.inputs@, "%"@ + table, 0);
    assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
        == was.inputs@[i].var by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    lemma_same_input(was.inputs@, is.inputs@, "%"@ + table, 0);
    assert(input_of(is, "%"@ + table) == Some(input));
    assert(read_term(was, input, name, ctx) == read_term(is, input, name, ctx));
    assert(gives(w, read_term(is, input, name, ctx), s, column_value(q, table, name)));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        s,
        column_value(q, table, name),
    ) by {}
}

/// What the lowering reads of a path is worth what the meaning gives it.
pub(super) proof fn lemma_path_worth(
    was: Lowering,
    is: Lowering,
    path: reading::Path,
    input: int,
    steps: Seq<Said>,
    whole: bool,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    r: Term,
)
    requires
        located(was, path) == Some((input, steps)),
        0 <= input < was.inputs@.len(),
        input <= usize::MAX,
        grows(was, is),
        fits(is, ctx, q, w, s),
        reads_column(was, path, whole, ctx, q),
        ({
            let source = was.inputs@[input].source;
            let written = written_as(steps);
            let now = is.inputs@[input];
            if names_itself(source) && own_name(written) is Some {
                let (name, seconds) = own_name(written)->0;
                !seconds && (ctx is Above ==> none_optional(was, input)) ==> reads(
                    r,
                    read_term(was, input, name, ctx),
                )
            } else if source is Stage {
                let bound = is_bound_of(was, source, written);
                let there = source matches Source::Stage(of) && was.stages.at(of@) matches Some(
                    stage,
                ) && stage.columns.at(written) is Some;
                there && !bound ==> reads(r, read_term(was, input, written, ctx)) && has(
                    now,
                    written,
                )
            } else {
                let name = read_name(steps, whole);
                reads(r, read_term(was, input, name, ctx)) && has(now, name)
            }
        }),
    ensures
        worth(
            w,
            r,
            s,
            if whole && ends_repeated(steps) {
                listing(meaning_whole(q, path))
            } else {
                field_value(q, path)
            },
        ),
{
    let written = written_as(steps);
    let source = was.inputs@[input].source;
    lemma_input_is(was.inputs@, path.of@, 0);
    assert(input_grows(was.inputs@[input], is.inputs@[input]));
    lemma_same_located(was, is, path);
    lemma_same_plain(was, is, path);
    assert(located(is, path) == Some((input, steps)));
    let expected = if whole && ends_repeated(steps) {
        listing(meaning_whole(q, path))
    } else {
        field_value(q, path)
    };
    if names_itself(source) && own_name(written) is Some {
        let (name, seconds) = own_name(written)->0;
        assert(read_term(was, input, name, ctx) == read_term(is, input, name, ctx));
        assert(comes_from(is.inputs@[input].source, seen(q, is.inputs@[input].var@).from));
        assert(gives(
            w,
            read_term(is, input, name, ctx),
            s,
            looked(record(seen(q, path.of@)), name),
        ));
    } else if source is Stage {
        assert(stage_fits(is, ctx, q, w, s, path));
        assert(read_term(was, input, written, ctx) == read_term(is, input, written, ctx));
        assert(!is_bound_of(is, source, written));
        assert(gives(w, read_term(is, input, written, ctx), s, field_value(q, path)));
    } else {
        assert(path_fits(is, ctx, q, w, s, path, whole));
        let name = read_name(steps, whole);
        assert(read_term(was, input, name, ctx) == read_term(is, input, name, ctx));
        assert(gives(w, read_term(is, input, name, ctx), s, expected));
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        s,
        expected,
    ) by {}
}

} // verus!
