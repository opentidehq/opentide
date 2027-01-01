//! What reading an expression of a hunt knows of its names, and the forms that only a
//! hunt has. A rule body is read with a context that knows nothing.

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use vstd::prelude::*;

use super::calls::gives_list;
#[cfg(verus_keep_ghost)]
use super::kinds::{
    absent_says, agreeing, allows, around_of, bucket_read, capped, catalogued_kind, column_says,
    each_tested, first_window, holds_time_of, kind_in, kind_of_function, kind_of_part,
    kind_of_what, kind_shape, kind_what, kind_when, last_known, lemma_first_window,
    lemma_first_window_kept, lemma_or, lemma_sure_before, levels_in, levels_most, lists_all,
    lists_in, lists_or, missing_says, name_kept, name_says, numbers_of, parts_in, parts_of_all,
    plain_what, same_what, sure_column_in, sure_in, tested, told_of, width_text, windows_of,
    windows_ordered,
};
#[cfg(verus_keep_ghost)]
use super::seen_to::{mentions, reads_window};
use super::{Agg, Whole, Window, Within};
use crate::ast;
use crate::catalog::Catalog;
use crate::reading::{
    Against, Form, Function, Held, Literal, Math, Over, Part, Says, Sign, What, part, spanned,
    strip,
};

/// Values by name: of one name, the last one put.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub(super) struct Named<V> {
    list: Vec<(String, V)>,
}

impl<V> Default for Named<V> {
    fn default() -> Self {
        Self { list: Vec::new() }
    }
}

verus! {

/// The last value that a list of names has for one.
pub(super) open spec fn value_in<V>(list: Seq<(String, V)>, name: Seq<char>) -> Option<V>
    decreases list.len(),
{
    if list.len() == 0 {
        None
    } else if list.last().0@ == name {
        Some(list.last().1)
    } else {
        value_in(list.drop_last(), name)
    }
}

impl<V> Named<V> {
    /// The value of a name.
    pub(super) closed spec fn at(self, name: Seq<char>) -> Option<V> {
        value_in(self.list@, name)
    }
}

/// A list without an entry of another name has the same value for a name.
proof fn lemma_other_removed<V>(list: Seq<(String, V)>, i: int, name: Seq<char>)
    requires
        0 <= i < list.len(),
        list[i].0@ != name,
    ensures
        value_in(list.remove(i), name) == value_in(list, name),
    decreases list.len(),
{
    if i == list.len() - 1 {
        assert(list.remove(i) =~= list.drop_last());
    } else {
        assert(list.remove(i).drop_last() =~= list.drop_last().remove(i));
        assert(list.remove(i).last() == list.last());
        lemma_other_removed(list.drop_last(), i, name);
    }
}

/// A list without a name has no value for it.
proof fn lemma_absent_name<V>(list: Seq<(String, V)>, name: Seq<char>)
    requires
        forall|k: int| 0 <= k < list.len() ==> (#[trigger] list[k]).0@ != name,
    ensures
        value_in(list, name) is None,
    decreases list.len(),
{
    if list.len() > 0 {
        assert(list[list.len() - 1].0@ != name);
        assert forall|k: int| 0 <= k < list.drop_last().len() implies (
        #[trigger] list.drop_last()[k]).0@ != name by {
            assert(list.drop_last()[k] == list[k]);
        }
        lemma_absent_name(list.drop_last(), name);
    }
}

} // verus!
#[verus_verify]
impl<V> Named<V> {
    /// The value of a name.
    #[verus_spec(r => ensures match r {
        Some(value) => self.at(name@) == Some(*value),
        None => self.at(name@) is None,
    })]
    pub(super) fn get(&self, name: &str) -> Option<&V> {
        let mut i = self.list.len();
        proof! { assert(self.list@.take(i as int) =~= self.list@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.list@.len(),
                value_in(self.list@, name@) == value_in(self.list@.take(i as int), name@),
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            proof! {
                assert(self.list@.take(i + 1).drop_last() =~= self.list@.take(i as int));
                assert(self.list@.take(i + 1).last() == self.list@[i as int]);
            }
            if self.list[i].0.as_str() == name {
                return Some(&self.list[i].1);
            }
        }
        None
    }

    /// Whether a name has a value.
    #[verus_spec(r => ensures r == self.at(name@) is Some)]
    pub(super) fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    /// Puts the value of a name.
    #[verus_spec(
        ensures
            forall|n: Seq<char>| #[trigger] final(self).at(n)
                == if n == name@ { Some(value) } else { old(self).at(n) },
    )]
    pub(super) fn insert(&mut self, name: String, value: V) {
        self.list.push((name, value));
        proof! {
            assert(self.list@.drop_last() =~= old(self).list@);
        }
    }

    /// Takes the value of a name away.
    #[verus_spec(
        ensures
            forall|n: Seq<char>| #[trigger] final(self).at(n)
                == if n == name@ { None } else { old(self).at(n) },
    )]
    pub(super) fn remove(&mut self, name: &str) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.list@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.list@[k]).0@ != name@,
                forall|n: Seq<char>| n != name@ ==>
                    #[trigger] value_in(self.list@, n) == value_in(old(self).list@, n),
            decreases self.list@.len() - i,
        ))]
        while i < self.list.len() {
            if self.list[i].0.as_str() == name {
                proof! {
                    assert forall|n: Seq<char>| n != name@ implies
                        #[trigger] value_in(self.list@.remove(i as int), n)
                            == value_in(self.list@, n) by {
                        lemma_other_removed(self.list@, i as int, n);
                    }
                }
                self.list.remove(i);
            } else {
                i += 1;
            }
        }
        proof! { lemma_absent_name(self.list@, name@); }
    }

    /// Takes every value away.
    #[verus_spec(
        ensures
            forall|n: Seq<char>| #[trigger] final(self).at(n) is None,
    )]
    pub(super) fn clear(&mut self) {
        self.list.clear();
    }
}

/// Takes a text out of some.
#[verus_spec(
    ensures
        forall|n: Seq<char>| #[trigger] is_among(final(texts)@, n)
            == (is_among(old(texts)@, n) && n != text@),
)]
fn drop_text(texts: &mut Vec<String>, text: &str) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] texts@[k])@ != text@,
            forall|n: Seq<char>| n != text@ ==>
                #[trigger] is_among(texts@, n) == is_among(old(texts)@, n),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if texts[i].as_str() == text {
            proof! {
                assert forall|n: Seq<char>| n != text@ implies
                    #[trigger] is_among(texts@.remove(i as int), n) == is_among(texts@, n) by {
                    lemma_among_removed(texts@, i as int, n);
                }
            }
            texts.remove(i);
        } else {
            i += 1;
        }
    }
}

/// What a column or an expression holds. A list is what no module says of a column, and
/// decides which function a name is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    /// A number, or the text `NaN` or `Infinity` that arithmetic may give.
    Number,
    /// A number, and never one of those texts.
    Sure,
    Text,
    Bool,
    Time,
    List,
    /// A list on some rows, and something else on others.
    Mixed,
}

#[verus_verify]
impl Kind {
    #[verus_spec(r => ensures r == kind_what(self))]
    pub(super) const fn what(self) -> Option<What> {
        match self {
            Self::Number | Self::Sure => Some(What::Number),
            Self::Text => Some(What::Text),
            Self::Bool => Some(What::Bool),
            Self::Time => Some(What::Time),
            Self::List | Self::Mixed => None,
        }
    }

    /// What is known of a value that is one of two.
    #[verus_spec(r => ensures r == agreeing(self, other))]
    pub(super) fn agrees(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Number, Self::Sure) | (Self::Sure, Self::Number) => Some(Self::Number),
            (Self::Number, Self::Number)
            | (Self::Sure, Self::Sure)
            | (Self::Text, Self::Text)
            | (Self::Bool, Self::Bool)
            | (Self::Time, Self::Time)
            | (Self::List, Self::List)
            | (Self::Mixed, Self::Mixed) => Some(self),
            _ => None,
        }
    }
}

/// Which of the values that an expression may have are lists.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Lists {
    /// None is.
    None,
    /// Some are.
    Some,
    /// Each is one, or null.
    All,
    /// It is null.
    Null,
}

#[verus_verify]
impl Lists {
    /// The same of one of two values.
    #[verus_spec(r =>
        ensures
            r == lists_or(self, other),
            forall|v| #[trigger] allows(r, v) == (allows(self, v) || allows(other, v)),
    )]
    const fn or(self, other: Self) -> Self {
        proof! { lemma_or(self, other); }
        match (self, other) {
            (Self::Null, one) | (one, Self::Null) => one,
            (Self::All, Self::All) => Self::All,
            (Self::None, Self::None) => Self::None,
            _ => Self::Some,
        }
    }
}

#[verus_spec(r => ensures r == kind_of_what(what), kind_what(r) == Some(what))]
const fn of_what(what: What) -> Kind {
    match what {
        What::Number => Kind::Number,
        What::Text => Kind::Text,
        What::Bool => Kind::Bool,
        What::Time => Kind::Time,
    }
}

/// What the commands a pipeline has passed say of its names.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Default)]
pub(super) struct Scope {
    /// A command made the columns: no name is a field of the event any more.
    pub fresh: bool,
    /// The names a command defined, in the order they were first defined.
    pub defined: Vec<String>,
    /// Those of them that a `let` only copied from a field of the event.
    pub copied: Vec<String>,
    /// The names that a `let` defined, and no other command.
    pub by_let: Vec<String>,
    /// The names that were read as a field of the event, which the events then have: one
    /// for each reading.
    pub stored: Vec<String>,
    /// `== null` is accepted in a filter.
    pub nulls: bool,
    /// A `group`, `sort` or `limit` has passed.
    pub capped: bool,
    /// What a column that a command made is known to hold.
    pub kinds: Named<Kind>,
}

verus! {

/// Whether one of some texts is this one.
pub open spec fn is_among(texts: Seq<String>, text: Seq<char>) -> bool {
    exists|i: int| 0 <= i < texts.len() && (#[trigger] texts[i])@ == text
}

/// Whether a name is the event's own field.
pub(super) closed spec fn is_raw(of: Scope, name: Seq<char>) -> bool {
    !of.fresh && !is_among(of.defined@, name)
}

/// A list of texts without one of them has every other.
proof fn lemma_among_removed(texts: Seq<String>, i: int, text: Seq<char>)
    requires
        0 <= i < texts.len(),
        texts[i]@ != text,
    ensures
        is_among(texts.remove(i), text) == is_among(texts, text),
{
    let left = texts.remove(i);
    if is_among(texts, text) {
        let k = choose|k: int| 0 <= k < texts.len() && (#[trigger] texts[k])@ == text;
        let at = if k < i {
            k
        } else {
            k - 1
        };
        assert(left[at] == texts[k]);
    }
    if is_among(left, text) {
        let k = choose|k: int| 0 <= k < left.len() && (#[trigger] left[k])@ == text;
        let at = if k < i {
            k
        } else {
            k + 1
        };
        assert(texts[at] == left[k]);
    }
}

} // verus!
/// Whether one of some texts is this one.
#[verus_spec(r => ensures r == is_among(texts@, text@))]
pub(super) fn has_text(texts: &[String], text: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] texts@[k])@ != text@,
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if texts[i].as_str() == text {
            proof! { assert(texts@[i as int]@ == text@); }
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Scope {
    /// Whether a name is the event's own field.
    #[verus_spec(r => ensures r == is_raw(*self, name@))]
    pub(super) fn raw(&self, name: &str) -> bool {
        !self.fresh && !has_text(&self.defined, name)
    }

    /// The columns a command made are all there are.
    #[verus_spec(
        ensures
            final(self).fresh,
            final(self).defined@.len() == 0,
            final(self).copied@.len() == 0,
            final(self).by_let@.len() == 0,
            forall|n: Seq<char>| #[trigger] final(self).kinds.at(n) == last_known(kinds@, n),
            final(self).nulls == old(self).nulls,
            final(self).capped == old(self).capped,
    )]
    pub(super) fn new_table(&mut self, kinds: Vec<(String, Option<Kind>)>) {
        self.fresh = true;
        self.defined.clear();
        self.copied.clear();
        self.by_let.clear();
        self.kinds.clear();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= kinds@.len(),
                self.fresh,
                self.defined@.len() == 0,
                self.copied@.len() == 0,
                self.by_let@.len() == 0,
                self.nulls == old(self).nulls,
                self.capped == old(self).capped,
                forall|n: Seq<char>| #[trigger] self.kinds.at(n)
                    == last_known(kinds@.take(i as int), n),
            decreases kinds@.len() - i,
        ))]
        while i < kinds.len() {
            proof! {
                assert(kinds@.take(i + 1).drop_last() =~= kinds@.take(i as int));
                assert(kinds@.take(i + 1).last() == kinds@[i as int]);
            }
            if let Some(kind) = kinds[i].1 {
                self.kinds.insert(kinds[i].0.clone(), kind);
            }
            i += 1;
        }
        proof! { assert(kinds@.take(i as int) =~= kinds@); }
    }

    /// A column beside the others, which is no copy.
    #[verus_spec(
        ensures
            is_among(final(self).defined@, name@),
            is_among(old(self).defined@, name@) ==> final(self).defined@ == old(self).defined@,
            !is_among(old(self).defined@, name@) ==> final(self).defined@.len()
                == old(self).defined@.len() + 1
                && final(self).defined@.drop_last() == old(self).defined@
                && final(self).defined@.last()@ == name@,
            final(self).kinds.at(name@) == kind,
            forall|n: Seq<char>| n != name@
                ==> #[trigger] final(self).kinds.at(n) == old(self).kinds.at(n),
            forall|n: Seq<char>| #[trigger] is_among(final(self).copied@, n)
                == (is_among(old(self).copied@, n) && n != name@),
            forall|n: Seq<char>| #[trigger] is_among(final(self).by_let@, n)
                == (is_among(old(self).by_let@, n) && n != name@),
            final(self).fresh == old(self).fresh,
            final(self).nulls == old(self).nulls,
            final(self).capped == old(self).capped,
    )]
    pub(super) fn defines(&mut self, name: &str, kind: Option<Kind>) {
        match kind {
            Some(kind) => {
                self.kinds.insert(name.to_owned(), kind);
            }
            None => {
                self.kinds.remove(name);
            }
        }
        drop_text(&mut self.copied, name);
        drop_text(&mut self.by_let, name);
        if !has_text(&self.defined, name) {
            self.defined.push(name.to_owned());
            proof! {
                assert(self.defined@.drop_last() =~= old(self).defined@);
                assert(self.defined@[self.defined@.len() - 1]@ == name@);
            }
        }
    }
}

/// The aggregates of the `group` whose assignments are being read.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Default)]
pub(super) struct Collected {
    pub aggs: Vec<Agg>,
    /// Where the value of the assignment being read is, and its name: the column of an
    /// aggregate that is all of it.
    pub direct: Option<(ByteSpan, String)>,
    /// The columns of the aggregates, and whether each gives a list.
    pub(super) lists: Named<bool>,
    /// The columns of the aggregates that give a number, and never `NaN`.
    pub(super) sure: Vec<String>,
    pub(super) made: usize,
    /// What is known of the names that the aggregates of a `group` read, which are those of the
    /// table before it: what its assignments read beside them is the new table. `None` where
    /// the command reads one table.
    pub(super) before: Option<Scope>,
}

#[verus_verify]
impl Collected {
    /// The aggregates of a command whose aggregate at a place has this name.
    #[verus_verify(external)]
    pub(super) fn of(at: ByteSpan, name: String) -> Self {
        Self {
            direct: Some((at, name)),
            ..Self::default()
        }
    }

    /// The column of the aggregate at a place: the assignment's name where the aggregate is all
    /// of it, else the next `$agg1`. `format!` has no spec: that the text is such a name is
    /// checked by `seen_to`. The count of them stops at `usize::MAX`, which no query reaches.
    #[verus_spec(r =>
        ensures
            match old(self).direct {
                Some((whole, name)) if whole == at => r@ == name@ && *final(self) == *old(self),
                _ => {
                    &&& final(self).made == if old(self).made < usize::MAX {
                        (old(self).made + 1) as usize
                    } else {
                        usize::MAX
                    }
                    &&& final(self).direct == old(self).direct
                    &&& final(self).aggs == old(self).aggs
                    &&& final(self).lists == old(self).lists
                }
            },
    )]
    pub(super) fn column(&mut self, at: ByteSpan) -> String {
        match &self.direct {
            Some((whole, name)) if whole.start == at.start && whole.end == at.end => name.clone(),
            _ => {
                self.made = self.made.saturating_add(1);
                format!("$agg{}", self.made)
            }
        }
    }
}

/// What the expression being read may name.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one fact of its own about where the expression stands"
)]
pub(crate) struct Cx {
    /// Whether the expression is of a hunt: a rule body has none of what follows.
    pub(crate) hunt: bool,
    /// The expression is an initial filter, which alone has the fields of a shortcut.
    pub(super) initial: bool,
    /// The expression is a condition of a filter, where `== null` waits for a table.
    pub(crate) filter: bool,
    pub(super) scope: Scope,
    /// The parameter of the function being read.
    pub(super) params: Vec<String>,
    /// What the same `let` has assigned so far.
    pub(super) assigned: Named<Part>,
    /// Inside an aggregate's argument, where a quoted number stays a text.
    pub(super) strict: bool,
    pub(super) group: Option<Collected>,
    /// The aggregates over the whole table of the command being read; `None` where the
    /// command takes none.
    pub(super) windows: Option<Vec<Window>>,
    /// The subqueries of the command being read.
    pub(super) within: Vec<Within>,
    /// How many pipelines this one is inside of.
    pub(super) nesting: u32,
}

/// The most parts of an assigned value that another assignment of its `let` reads.
#[verus_verify]
pub(super) const MOST_ASSIGNED: u32 = 32;

#[verus_verify]
impl Cx {
    #[verus_verify(external)]
    pub(crate) fn rule() -> Self {
        Self::default()
    }

    #[verus_verify(external)]
    pub(super) fn hunt() -> Self {
        Self {
            hunt: true,
            ..Self::default()
        }
    }

    /// Whether a filter here accepts `== null`.
    #[verus_verify(external)]
    pub(crate) const fn scope_nulls(&self) -> bool {
        self.scope.nulls
    }

    /// A context for a pipeline inside this one, which has none of its names.
    #[verus_verify(external)]
    pub(super) fn inner(&self) -> Self {
        Self {
            nesting: self.nesting,
            ..Self::hunt()
        }
    }

    /// What a name stands for where it is written. One that begins with `$` (`\$sort0`) is
    /// refused: a module's own columns have such names. A name that is read as a field of the
    /// event is kept with those that the events have.
    #[verus_spec(r =>
        ensures
            name_says(*old(self), name, at, levels, r),
            name_kept(*old(self), *final(self), name),
    )]
    pub(crate) fn name(&mut self, name: String, at: ByteSpan, levels: u32) -> Says {
        if !self.hunt {
            return Says::Field(name);
        }
        if name.as_str().unicode_len() > 0 && name.as_str().get_char(0) == '$' {
            return Says::Refused;
        }
        if has_text(&self.params, &name) {
            return Says::Element(name);
        }
        let read = self.column(name.clone());
        let Some(assigned) = self.assigned.get(&name) else {
            if self.scope.raw(&name) {
                self.scope.stored.push(name);
            }
            return read;
        };
        // No page says whether a `let` reads what it has just assigned.
        let parts = parts_of(assigned);
        let deep = levels_of(assigned);
        let cost = if parts <= deep { parts } else { deep };
        if parts > MOST_ASSIGNED || levels < cost.saturating_add(2) {
            return Says::Other(Form::Deep);
        }
        let read = Part { at, says: read };
        Says::Either(
            "same-command-name".to_owned(),
            Box::new(read),
            Box::new(copy_of(assigned)),
        )
    }

    /// A name as the command finds it: a field of the event, or a column.
    #[verus_spec(r => ensures column_says(*self, name@, r))]
    pub(super) fn column(&self, name: String) -> Says {
        if self.scope.raw(&name) {
            if !self.strict {
                return Says::Field(name);
            }
            let held = Held {
                what: catalogued(&name).map(of_what_kind),
                own: false,
            };
            let column = if name.as_str() == "timestamp" {
                "$time".to_owned()
            } else {
                name
            };
            return Says::Column(column, held);
        }
        let held = Held {
            what: self.scope.kinds.get(&name).copied().and_then(Kind::what),
            own: !self.strict && has_text(&self.scope.copied, &name),
        };
        Says::Column(name, held)
    }

    /// Whether a name holds times after the commands that are read.
    #[verus_spec(r => ensures r == holds_time_of(*self, name@))]
    fn holds_time(&self, name: &str) -> bool {
        if self.scope.raw(name) {
            return matches!(catalogued(name), Some(Kind::Time));
        }
        matches!(self.scope.kinds.get(name), Some(Kind::Time))
    }

    /// Whether a value is a field of the event as it is, or a copy of one.
    // unproved(library): it reads a `rowan` tree or the catalogue
    #[verus_verify(external)]
    pub(super) fn copies(&self, of: &ast::Expr) -> bool {
        let ast::Expr::Field(field) = of else {
            return false;
        };
        crate::reading::field_name(field).is_some_and(|name| {
            !name.starts_with('$')
                && !self.assigned.contains_key(&name)
                && (self.scope.raw(&name) || self.scope.copied.contains(&name))
        })
    }

    /// What an expression is known to hold. Whether a number of it is never `NaN` is read
    /// through the windows, which reach one another: the reading ends, and is the one of
    /// [`kind_in`], where each reads only those before it. `seen_to` asks that of every hunt
    /// that is given, but no proof has it here, since the name of a window's column is made by
    /// `format!`, of which nothing is said.
    #[verus_spec(r =>
        ensures
            kind_shape(lists_in(*self, *of), kind_of_part(*of), r),
            windows_ordered(windows_of(*self)) ==> r == kind_in(*self, *of),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn kind(&self, of: &Part) -> Option<Kind> {
        match self.lists(of) {
            Lists::All => Some(Kind::List),
            Lists::Some => Some(Kind::Mixed),
            Lists::None | Lists::Null => match kind_of(of) {
                Some(what) => {
                    if matches!(what, What::Number) && self.is_sure(of) {
                        Some(Kind::Sure)
                    } else {
                        Some(of_what(what))
                    }
                }
                None => None,
            },
        }
    }

    /// Whether what gives a number never gives `NaN` or `Infinity`: what the lowering's
    /// `maybe_nan` asks, and of a column what the commands before say.
    #[verus_spec(r =>
        ensures
            windows_ordered(windows_of(*self))
                ==> r == sure_in(*self, *of, windows_of(*self).len() as int),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn is_sure(&self, of: &Part) -> bool {
        proof_decl! { let ghost n = windows_of(*self).len() as int; }
        proof! { reveal_with_fuel(sure_in, 2); }
        match &of.says {
            // A literal below 0.
            Says::Minus(of) => matches!(of.says, Says::Literal(Literal::Number(_))),
            Says::Math(..) => false,
            Says::Call(f, _, args) => match f {
                Function::Number | Function::ListSum | Function::ListMean => false,
                Function::ListMin | Function::ListMax => false,
                Function::Min | Function::Max => {
                    let mut i = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            i <= args@.len(),
                            windows_ordered(windows_of(*self)) ==> forall|k: int|
                                0 <= k < i ==> sure_in(*self, #[trigger] args@[k], n),
                        decreases args@.len() - i,
                    ))]
                    while i < args.len() {
                        if !self.is_sure(&args[i]) {
                            return false;
                        }
                        i += 1;
                    }
                    true
                }
                _ => true,
            },
            Says::Choose(_, a, b) | Says::Either(_, a, b) => self.is_sure(a) && self.is_sure(b),
            Says::Column(name, held) => {
                proof! { lemma_first_window(windows_of(*self), n, name@); }
                self.sure_column(name, *held)
            }
            _ => true,
        }
    }

    /// The same of a column.
    #[verus_spec(r =>
        ensures
            windows_ordered(windows_of(*self))
                ==> r == sure_column_in(*self, name@, held, windows_of(*self).len() as int),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn sure_column(&self, name: &str, held: Held) -> bool {
        proof_decl! {
            let ghost all = windows_of(*self);
            let ghost n = all.len() as int;
        }
        if let Some(windows) = &self.windows {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all.len(),
                    windows@ == all,
                    first_window(all, i as int, name@) is None,
                decreases all.len() - i,
            ))]
            while i < windows.len() {
                if windows[i].column.as_str() == name {
                    proof! {
                        assert(first_window(all, i + 1, name@) == Some(i as int));
                        lemma_first_window_kept(all, i + 1, n, name@);
                    }
                    let window = &windows[i];
                    if matches!(window.gives, Whole::Count) {
                        return true;
                    }
                    return match &window.of {
                        Some(of) => {
                            proof! {
                                if windows_ordered(all) {
                                    assert forall|j: int| i <= j < all.len() implies !mentions(
                                        *of,
                                        (#[trigger] all[j]).column@,
                                    ) by {
                                        if mentions(*of, all[j].column@) {
                                            assert(reads_window(all, i as int, j));
                                        }
                                    }
                                    lemma_sure_before(*self, *of, i as int, n);
                                }
                            }
                            self.numbers(of)
                        }
                        None => false,
                    };
                }
                i += 1;
            }
        }
        proof! {
            lemma_first_window(all, n, name@);
            assert(first_window(all, n, name@) is None);
        }
        match &self.group {
            Some(group) if group.lists.contains_key(name) => return has_text(&group.sure, name),
            _ => {}
        }
        if self.scope.raw(name) {
            return matches!(held.what, Some(What::Number));
        }
        matches!(self.scope.kinds.get(name), Some(Kind::Sure))
    }

    /// Whether the values of an expression are surely numbers or null.
    #[verus_spec(r =>
        ensures
            windows_ordered(windows_of(*self)) ==> r == numbers_of(*self, *of),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn numbers(&self, of: &Part) -> bool {
        matches!(self.kind(of), Some(Kind::Sure | Kind::Time))
    }

    /// Whether a value is a list. Of several values that it may be, a null says nothing.
    #[verus_spec(r =>
        ensures
            r == lists_in(*self, *of),
        decreases of,
    )]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(super) fn lists(&self, of: &Part) -> Lists {
        proof! { reveal_with_fuel(lists_in, 1); }
        match &of.says {
            Says::Column(name, _) => {
                let of_group = match &self.group {
                    Some(group) => group.lists.get(name),
                    None => None,
                };
                match of_group {
                    Some(list) => told(*list),
                    None => match self.scope.kinds.get(name) {
                        Some(Kind::List) => Lists::All,
                        Some(Kind::Mixed) => Lists::Some,
                        _ => Lists::None,
                    },
                }
            }
            Says::Call(_, name, _) => told(gives_list(name)),
            Says::Over(Over::Map | Over::Filter, ..) => Lists::All,
            Says::Choose(_, a, b) | Says::Either(_, a, b) => self.lists(a).or(self.lists(b)),
            Says::Any(parts) => {
                let mut all = Lists::Null;
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= parts@.len(),
                        all == lists_all(*self, parts@.take(i as int)),
                    decreases parts@.len() - i,
                ))]
                while i < parts.len() {
                    proof! {
                        assert(parts@.take(i + 1).drop_last() =~= parts@.take(i as int));
                        assert(parts@.take(i + 1).last() == parts@[i as int]);
                    }
                    all = all.or(self.lists(&parts[i]));
                    i += 1;
                }
                proof! { assert(parts@.take(i as int) =~= parts@); }
                all
            }
            Says::Literal(Literal::Null) => Lists::Null,
            _ => Lists::None,
        }
    }

    /// `x == null` where SentinelOne accepts it: `x` is not there.
    #[verus_spec(r => ensures absent_says(at, left, null, r))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn absent(at: ByteSpan, left: Part, null: Part) -> Says {
        match left.says {
            // Of several fields, each is asked by itself.
            Says::Each(all, fields) => {
                let mut fields = fields;
                let mut tests: Vec<Part> = Vec::new();
                proof_decl! { let ghost asked = fields@; }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        tests@.len() + fields@.len() == asked.len(),
                        fields@ == asked.skip(tests@.len() as int),
                        forall|i: int| 0 <= i < tests@.len() ==>
                            tested(at, asked[i], null, #[trigger] tests@[i]),
                    decreases fields@.len(),
                ))]
                while !fields.is_empty() {
                    let field = fields.remove(0);
                    let test = if matches!(field.says, Says::Shortcut) {
                        field
                    } else {
                        let says = missing(at, field, &null);
                        Part { at, says }
                    };
                    tests.push(test);
                    proof! {
                        assert(fields@ =~= asked.skip(tests@.len() as int));
                    }
                }
                if all {
                    Says::All(tests)
                } else {
                    Says::Any(tests)
                }
            }
            says => missing(at, Part { at: left.at, says }, &null),
        }
    }

    /// `#hash` compared with something in an initial filter: the fields SentinelOne
    /// documents of that kind, and whatever else it searches. `None` where it stays a
    /// shortcut.
    // unproved(library): it reads a `rowan` tree or the catalogue
    #[verus_verify(external)]
    pub(crate) fn shortcut(
        &mut self,
        of: &ast::ShortcutField,
        values: Option<usize>,
        levels: u32,
    ) -> Option<Part> {
        if !self.initial {
            return None;
        }
        let token = of.shortcut_token()?;
        let written = token.text().trim_start_matches('#').to_ascii_lowercase();
        let fields = shortcut_fields(&written);
        // What is not a value or a field is written for one field alone.
        let cheap = match values {
            Some(values) => fields.len().saturating_mul(values.max(1)) <= 10_000,
            None => fields.len() <= 1,
        };
        if fields.is_empty() || !cheap {
            return None;
        }
        let at = spanned(of.syntax());
        let mut parts: Vec<Part> = Vec::with_capacity(fields.len() + 1);
        for field in fields {
            let says = self.name(field.to_owned(), at, levels);
            parts.push(Part { at, says });
        }
        parts.push(Part {
            at,
            says: Says::Shortcut,
        });
        Some(Part {
            at,
            says: Says::Each(false, parts),
        })
    }

    /// The side of an `in` that is a field: a quoted number is converted for it inside
    /// an aggregate too.
    // unproved(library): it reads a `rowan` tree or the catalogue
    #[verus_verify(external)]
    pub(crate) fn listed(&mut self, of: &ast::Expr, levels: u32) -> Part {
        let strict = self.strict;
        if matches!(strip(of.clone()), ast::Expr::Field(_)) {
            self.strict = false;
        }
        let made = part(of, levels, self);
        self.strict = strict;
        made
    }

    /// `field in (query | …)`: what the query finds, where the field is the event's and
    /// the query gives a column of its name.
    ///
    /// SentinelOne tests the field as it is stored, wherever the filter stands. "On a field
    /// created by `let` it matches nothing": it is one of no values. Of one that a `let`
    /// overwrote, the table no longer has the stored value, so the test is not said.
    /// A tenant's events may have fields that the catalogue lacks: a field counts as created
    /// where the catalogue lacks it and nothing before the end of this subquery reads it from
    /// the events.
    // unproved(library): it reads a `rowan` tree or the catalogue
    #[verus_verify(external)]
    pub(crate) fn member(&mut self, left: &Part, query: &ast::Subquery, levels: u32) -> Against {
        let at = spanned(query.syntax());
        let other = Against::Part(Box::new(Part {
            at,
            says: Says::Other(Form::Subquery),
        }));
        if self.scope.capped {
            return other;
        }
        let (name, by_let) = match &left.says {
            Says::Field(name) => (name, false),
            Says::Column(name, _) if self.scope.by_let.contains(name) => (name, true),
            _ => return other,
        };
        let stages: Vec<ast::Stage> = query.stages().collect();
        let mut inner = self.inner();
        let made = super::read::pipeline(&mut inner, query.expr(), &stages, at, levels);
        let counted = inner.holds_time(name);
        self.scope.stored.extend(inner.scope.stored);
        if !made.columns.is_some_and(|columns| columns.contains(name)) {
            return other;
        }
        if by_let {
            return if self.scope.stored.contains(name) || Catalog::cached().field(name).is_some() {
                other
            } else {
                Against::List(Vec::new())
            };
        }
        let n = self.within.len();
        self.within.push(Within {
            hunt: made.hunt,
            column: name.clone(),
            counted,
        });
        Against::Part(Box::new(Part {
            at,
            says: Says::Found(n),
        }))
    }
}

/// A part once more: its derived `clone`, of which a proof says only that it is one.
// Trusted: Verus does not read a derived `clone`, and this crate forbids `unsafe`, so no
// `assume_specification` can stand for it.
#[verus_verify(external_body)]
#[verus_spec(r => ensures cloned(*of, r), r.at == of.at)]
pub(super) fn copy_of(of: &Part) -> Part {
    of.clone()
}

/// Of a list, and of what is none.
#[verus_spec(r => ensures r == told_of(list))]
fn told(list: bool) -> Lists {
    if list { Lists::All } else { Lists::None }
}

/// That a value is not there: `!(x != null)`.
#[verus_spec(r => ensures missing_says(at, of, *null, r))]
fn missing(at: ByteSpan, of: Part, null: &Part) -> Says {
    let present = Says::Compare(
        Box::new(of),
        Sign::Ne,
        Against::Part(Box::new(copy_of(null))),
    );
    Says::Not(Box::new(Part { at, says: present }))
}

/// What a published field holds.
// unproved(library): it reads the catalogue
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == catalogued_kind(name@))]
fn catalogued(name: &str) -> Option<Kind> {
    match Catalog::cached().field(name)?.ty.as_str() {
        "number" => Some(Kind::Sure),
        "string" => Some(Kind::Text),
        "boolean" => Some(Kind::Bool),
        "timestamp" if name == "timestamp" => Some(Kind::Time),
        _ => None,
    }
}

/// The kinds a field has are all ones a module says.
#[verus_spec(r =>
    ensures
        r == match kind_what(kind) { Some(what) => what, None => What::Number },
)]
const fn of_what_kind(kind: Kind) -> What {
    match kind {
        Kind::Text => What::Text,
        Kind::Bool => What::Bool,
        Kind::Time => What::Time,
        Kind::Number | Kind::Sure | Kind::List | Kind::Mixed => What::Number,
    }
}

/// What a time is where it is added or put beside another value: a number.
#[verus_spec(r => ensures r == plain_what(what))]
const fn plain(what: Option<What>) -> Option<What> {
    match what {
        Some(What::Time) => Some(What::Number),
        other => other,
    }
}

/// What both of two give, where they give the same.
#[verus_spec(r => ensures r == same_what(a, b))]
const fn same(a: Option<What>, b: Option<What>) -> Option<What> {
    match (a, b) {
        (Some(What::Number), Some(What::Number)) => Some(What::Number),
        (Some(What::Text), Some(What::Text)) => Some(What::Text),
        (Some(What::Bool), Some(What::Bool)) => Some(What::Bool),
        (Some(What::Time), Some(What::Time)) => Some(What::Time),
        _ => None,
    }
}

/// What an expression is known to give, as the lowering's `meaning::kind_of` defines it.
#[verus_spec(r =>
    ensures
        r == kind_of_part(*of),
    decreases of,
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn kind_of(of: &Part) -> Option<What> {
    proof! { reveal_with_fuel(kind_of_part, 1); }
    match &of.says {
        Says::All(_) | Says::Not(_) | Says::Compare(..) | Says::Pattern(_) => Some(What::Bool),
        Says::Any(parts) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= parts@.len(),
                    forall|k: int| 0 <= k < i ==>
                        kind_of_part(#[trigger] parts@[k]) == Some(What::Bool),
                decreases parts@.len() - i,
            ))]
            while i < parts.len() {
                if !matches!(kind_of(&parts[i]), Some(What::Bool)) {
                    return None;
                }
                i += 1;
            }
            Some(What::Bool)
        }
        Says::Minus(_) => Some(What::Number),
        Says::Math(a, Math::Plus, b) => {
            let (a, b) = (kind_of(a), kind_of(b));
            if matches!(a, Some(What::Text)) || matches!(b, Some(What::Text)) {
                Some(What::Text)
            } else if matches!(plain(a), Some(What::Number))
                && matches!(plain(b), Some(What::Number))
            {
                Some(What::Number)
            } else {
                None
            }
        }
        Says::Math(..) => Some(What::Number),
        Says::Choose(_, a, b) | Says::Either(_, a, b) => same(plain(kind_of(a)), plain(kind_of(b))),
        Says::Call(f, _, args) => kind_of_call(*f, args.as_slice()),
        Says::Field(name) => match catalogued(name) {
            Some(kind) => kind.what(),
            None => None,
        },
        Says::Column(_, held) => held.what,
        Says::Over(Over::Any | Over::All, ..) => Some(What::Bool),
        Says::Literal(Literal::Text(_)) => Some(What::Text),
        Says::Literal(Literal::Number(_)) => Some(What::Number),
        Says::Literal(Literal::Bool(_)) => Some(What::Bool),
        _ => None,
    }
}

/// What a call is known to give.
#[verus_spec(r =>
    ensures
        r == kind_of_function(f, args@),
    decreases args@, 1int,
)]
fn kind_of_call(f: Function, args: &[Part]) -> Option<What> {
    use Function as F;
    proof! { reveal_with_fuel(kind_of_function, 1); }
    match f {
        F::Abs | F::Ceiling | F::Floor | F::Sqrt | F::Exp | F::Ln | F::Log | F::Pow => {
            Some(What::Number)
        }
        F::Len | F::Number | F::Start | F::End | F::Span | F::Percent | F::Size => {
            Some(What::Number)
        }
        F::ListSum | F::ListMean | F::ListMin | F::ListMax => Some(What::Number),
        F::Lower | F::Upper | F::Trim | F::TrimStart | F::TrimEnd => Some(What::Text),
        F::Substr | F::Replace | F::Join | F::ToJson | F::Text => Some(What::Text),
        F::Bool | F::IsEmpty | F::IsBlank | F::IsText => Some(What::Bool),
        F::IsIp | F::IsIpv4 | F::IsIpv6 => Some(What::Bool),
        F::InSubnet | F::IsRfc1918 | F::IsRfc4193 | F::Has => Some(What::Bool),
        F::Min | F::Max => {
            if args.len() == 2 {
                same(plain(kind_of(&args[0])), plain(kind_of(&args[1])))
            } else {
                None
            }
        }
        F::Bucket => {
            if bucketed(args) {
                Some(What::Time)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Whether a `timebucket` has a width that is read, of a time where it names one.
#[verus_spec(r =>
    ensures
        r == bucket_read(args@),
    decreases args@, 0int,
)]
fn bucketed(args: &[Part]) -> bool {
    proof! { reveal_with_fuel(bucket_read, 1); }
    let unit = if args.len() == 1 {
        &args[0]
    } else if args.len() == 2 && matches!(kind_of(&args[0]), Some(What::Time)) {
        &args[1]
    } else {
        return false;
    };
    match &unit.says {
        Says::Literal(Literal::Text(unit)) => is_width(unit),
        _ => false,
    }
}

/// Whether a text names a length of `timebucket`: `1h`, `5 minutes`.
// unproved(library): it trims and parses a text with the library
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == width_text(unit@))]
pub(super) fn is_width(unit: &str) -> bool {
    let unit = unit.trim();
    let word = unit.trim_start_matches(|c: char| c.is_ascii_digit());
    let digits = unit.len() - word.len();
    let number: Option<i64> = if digits == 0 {
        Some(1)
    } else {
        unit.get(..digits).and_then(|of| of.parse().ok())
    };
    let seconds: i64 = match word.trim() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hrs" | "hour" | "hours" => 3600,
        "d" | "day" | "days" => 86_400,
        _ => return false,
    };
    number
        .and_then(|n| n.checked_mul(seconds))
        .and_then(|n| n.checked_mul(1_000_000_000))
        .is_some_and(|length| length > 0)
}

/// The catalogued fields a shortcut searches, by how their names end.
fn endings(shortcut: &str) -> &'static [&'static str] {
    match shortcut {
        "cmdline" => &[".cmdline"],
        "filepath" => &[".file.path", ".image.path", "module.path"],
        "hash" => &[".md5", ".sha1", ".sha256"],
        "ip" => &[".ip.address"],
        "md5" => &[".md5"],
        "name" => &["process.name", "parent.name"],
        "sha1" => &[".sha1"],
        "sha256" => &[".sha256"],
        "storylineid" => &[".storyline.id"],
        "uid" => &[".uid"],
        "username" => &["process.user", "parent.user"],
        _ => &[],
    }
}

fn shortcut_fields(name: &str) -> Vec<&'static str> {
    Catalog::cached()
        .fields
        .iter()
        .map(|field| field.name.as_str())
        .filter(|field| {
            if name == "dns" {
                field.starts_with("event.dns.")
            } else {
                endings(name).iter().any(|end| field.ends_with(end))
            }
        })
        .collect()
}

/// How many levels of the module a small value is: what reading it costs, but that a choice
/// and its test are counted as they are written.
#[verus_spec(r =>
    ensures
        r == levels_in(*of),
    decreases of,
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn levels_of(of: &Part) -> u32 {
    proof! { reveal_with_fuel(levels_in, 1); }
    match &of.says {
        Says::Choose(when, a, b) => {
            let written = max_of(levels_of(when), levels_of(a)).saturating_add(3);
            max_of(written, levels_of(b).saturating_add(1))
        }
        Says::Either(_, a, b) => max_of(levels_of(a), levels_of(b)).saturating_add(2),
        Says::Compare(of, _, Against::Part(with)) => {
            max_of(levels_of(of), levels_of(with)).saturating_add(4)
        }
        Says::Not(of) => levels_of(of).saturating_add(1),
        Says::Call(f, _, args) => {
            let mut most = 0;
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= args@.len(),
                    most == levels_most(args@.take(i as int)),
                decreases args@.len() - i,
            ))]
            while i < args.len() {
                proof! {
                    assert(args@.take(i + 1).drop_last() =~= args@.take(i as int));
                    assert(args@.take(i + 1).last() == args@[i as int]);
                }
                most = max_of(most, levels_of(&args[i]));
                i += 1;
            }
            proof! { assert(args@.take(i as int) =~= args@); }
            most.saturating_add(crate::reading::around(*f))
        }
        Says::Column(..) | Says::Field(_) | Says::Literal(_) => 1,
        // What else is written around its parts is counted by them.
        _ => parts_of(of).saturating_mul(4),
    }
}

/// The greater of two.
#[verus_spec(r => ensures r == if a >= b { a } else { b })]
const fn max_of(a: u32, b: u32) -> u32 {
    if a >= b { a } else { b }
}

/// How many parts a part is made of, itself one, up to `u32::MAX`.
#[verus_spec(r =>
    ensures
        r == capped(parts_in(*of)),
    decreases of,
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn parts_of(of: &Part) -> u32 {
    proof! { reveal_with_fuel(parts_in, 1); }
    let one: u32 = 1;
    match &of.says {
        Says::All(list) | Says::Any(list) | Says::Each(_, list) | Says::Call(_, _, list) => {
            let mut count = one;
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= list@.len(),
                    count == capped((1 + parts_of_all(list@.take(i as int))) as nat),
                decreases list@.len() - i,
            ))]
            while i < list.len() {
                proof! {
                    assert(list@.take(i + 1).drop_last() =~= list@.take(i as int));
                    assert(list@.take(i + 1).last() == list@[i as int]);
                }
                count = count.saturating_add(parts_of(&list[i]));
                i += 1;
            }
            proof! { assert(list@.take(i as int) =~= list@); }
            count
        }
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => one.saturating_add(parts_of(of)),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => {
            one.saturating_add(parts_of(a)).saturating_add(parts_of(b))
        }
        Says::Choose(a, b, c) => one
            .saturating_add(parts_of(a))
            .saturating_add(parts_of(b))
            .saturating_add(parts_of(c)),
        Says::Compare(of, _, Against::Part(with)) => one
            .saturating_add(parts_of(of))
            .saturating_add(parts_of(with)),
        Says::Compare(of, _, Against::List(values)) => {
            let listed = u32::try_from(values.len()).unwrap_or(u32::MAX);
            one.saturating_add(listed).saturating_add(parts_of(of))
        }
        _ => one,
    }
}
