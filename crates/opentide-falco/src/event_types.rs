//! The event types a syscall rule's condition can narrow to (Falco's
//! `LOAD_NO_EVTTYPE`): the set of event codes a condition admits, and the
//! evaluation of `evt.type`, `evt.num` and `syscall.type` comparisons over
//! them. A domain module of ADR 0017.

use crate::loader::expand_lists;
use crate::{Catalog, Context, expr};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::nat_count_ones;

// Event-code sets, proved with Verus (#2643): every set holds codes of the
// universe only (`CodeSet::wf`: no bit at or past its size), `intersect`,
// `unite` and `invert` are intersection, union and complement within the
// universe, and `len` is the number of codes held. A normal build erases the
// specs and proofs.
/// The universe of event codes, read once: each code's bit.
#[verus_verify]
struct Universe {
    bits: std::collections::HashMap<&'static str, usize>,
    /// The number of codes, `Catalog::all_codes`'s.
    size: usize,
    words: usize,
    /// Every code's bit set, built once.
    full: Vec<u64>,
}

#[verus_verify]
impl Universe {
    /// The universe: built once, the same on every call.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r.size == universe_size())]
    fn get() -> &'static Universe {
        static UNIVERSE: std::sync::OnceLock<Universe> = std::sync::OnceLock::new();
        UNIVERSE.get_or_init(|| {
            let all = &Catalog::cached().all_codes;
            let bits = all
                .iter()
                .enumerate()
                .map(|(i, c)| (c.as_str(), i))
                .collect();
            Universe::new(all.len(), bits)
        })
    }

    /// The universe of `size` codes, each named in `bits`.
    #[verus_spec(r => ensures r.size == size)]
    fn new(size: usize, bits: std::collections::HashMap<&'static str, usize>) -> Self {
        let words = if size.is_multiple_of(64) {
            size / 64
        } else {
            size / 64 + 1
        };
        let mut full = vec![0u64; words];
        proof! {
            assert forall|k: int| #[trigger] member(full@, k) implies false by {
                lemma_bit_zero((k % 64) as u64);
            }
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                words == words_for(size as int),
                full.len() == words,
                0 <= i <= size,
                forall|k: int| #[trigger] member(full@, k) <==> 0 <= k < i,
            decreases size - i,
        ))]
        while i < size {
            proof! {
                assert(i / 64 < words) by (nonlinear_arith)
                    requires
                        i < size,
                        words == words_for(size as int),
                ;
            }
            let at = i / 64;
            let w = full[at] | (1u64 << (i % 64) as u64);
            proof_decl! { let ghost before = full@; }
            full.set(at, w);
            proof! {
                assert(full@[at as int] == w);
                assert forall|k: int| #[trigger] member(full@, k) <==> 0 <= k < i + 1 by {
                    assert(member(before, k) <==> 0 <= k < i);
                    if 0 <= k < 64 * full.len() {
                        lemma_bit_or_shift(before[k / 64], (i % 64) as u64, (k % 64) as u64);
                        if k / 64 != at {
                            assert(full@[k / 64] == before[k / 64]);
                        }
                        assert(k == i <==> (k / 64 == at && k % 64 == i % 64)) by (nonlinear_arith)
                            requires
                                at == i / 64,
                                0 <= k,
                        ;
                    } else {
                        assert(i < 64 * full.len()) by (nonlinear_arith)
                            requires
                                i < size,
                                full.len() == words_for(size as int),
                        ;
                    }
                }
            }
            i += 1;
        }
        Universe {
            bits,
            size,
            words,
            full,
        }
    }
}

/// A set of event codes, one bit per code of `Catalog::all_codes` (in its
/// order): the sets [`EventCodes`] intersects, unites and inverts at every
/// node of a condition. Sets of strings cloned the whole universe at each
/// leaf, most of a rule's analysis (ADR 0014 §1).
#[verus_verify]
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct CodeSet(pub(crate) Vec<u64>);

#[verus_verify]
impl CodeSet {
    /// No code.
    #[verus_spec(r => ensures r.wf(), r@ == ISet::<int>::empty())]
    fn empty() -> Self {
        let u = Universe::get();
        proof! {
            use_type_invariant(u);
        }
        let r = CodeSet(vec![0u64; u.words]);
        proof! {
            assert forall|k: int| !#[trigger] member(r.0@, k) by {
                if 0 <= k < 64 * r.0.len() {
                    lemma_bit_zero((k % 64) as u64);
                }
            }
            assert(r@ =~= ISet::<int>::empty());
        }
        r
    }

    /// Every code of the universe.
    #[verus_spec(r => ensures r.wf(), r@ == ISet::new(|k: int| 0 <= k < universe_size()))]
    fn all() -> Self {
        let u = Universe::get();
        proof! {
            use_type_invariant(u);
        }
        let r = CodeSet(u.full.clone());
        proof! {
            assert(r.0@ =~= u.full@);
            assert(r@ =~= ISet::new(|k: int| 0 <= k < universe_size()));
        }
        r
    }

    /// Adds the code of index `i`; an index outside the universe changes
    /// nothing.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == if i < universe_size() { old(self)@.insert(i as int) } else { old(self)@ },
    )]
    fn insert_index(&mut self, i: usize) {
        let u = Universe::get();
        proof! {
            use_type_invariant(u);
        }
        if i >= u.size {
            return;
        }
        proof! {
            assert(i / 64 < self.0.len()) by (nonlinear_arith)
                requires
                    i < universe_size(),
                    self.0.len() == words_for(universe_size() as int),
            ;
        }
        let at = i / 64;
        let w = self.0[at] | (1u64 << (i % 64) as u64);
        proof_decl! { let ghost before = self.0@; }
        self.0.set(at, w);
        proof! {
            assert forall|k: int| #[trigger] member(self.0@, k) == (member(before, k) || k == i) by {
                if 0 <= k < 64 * self.0.len() {
                    lemma_bit_or_shift(before[k / 64], (i % 64) as u64, (k % 64) as u64);
                    if k / 64 != at {
                        assert(self.0@[k / 64] == before[k / 64]);
                    }
                    assert(k == i <==> (k / 64 == at && k % 64 == i % 64)) by (nonlinear_arith)
                        requires
                            at == i / 64,
                            0 <= k,
                    ;
                } else {
                    assert(i < 64 * self.0.len()) by (nonlinear_arith)
                        requires
                            i < universe_size(),
                            self.0.len() == words_for(universe_size() as int),
                    ;
                }
            }
            assert(self@ =~= old(self)@.insert(i as int));
        }
    }

    /// The codes in both sets.
    #[verus_spec(
        requires
            old(self).wf(),
            other.wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.intersect(other@),
    )]
    fn intersect(&mut self, other: &Self) {
        proof_decl! { let ghost before = self.0@; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.0.len() == before.len(),
                before.len() == other.0.len(),
                0 <= i <= self.0.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] self.0@[j] == before[j] & other.0@[j],
                forall|j: int| i <= j < self.0.len() ==> #[trigger] self.0@[j] == before[j],
            decreases self.0.len() - i,
        ))]
        while i < self.0.len() {
            let w = self.0[i] & other.0[i];
            self.0.set(i, w);
            i += 1;
        }
        proof! {
            assert forall|k: int| #[trigger] member(self.0@, k) == (member(before, k) && member(other.0@, k)) by {
                if 0 <= k < 64 * self.0.len() {
                    lemma_bit_and(before[k / 64], other.0@[k / 64], (k % 64) as u64);
                }
            }
            assert(self@ =~= old(self)@.intersect(other@));
        }
    }

    /// The codes in either set.
    #[verus_spec(
        requires
            old(self).wf(),
            other.wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.union(other@),
    )]
    fn unite(&mut self, other: &Self) {
        proof_decl! { let ghost before = self.0@; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.0.len() == before.len(),
                before.len() == other.0.len(),
                0 <= i <= self.0.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] self.0@[j] == before[j] | other.0@[j],
                forall|j: int| i <= j < self.0.len() ==> #[trigger] self.0@[j] == before[j],
            decreases self.0.len() - i,
        ))]
        while i < self.0.len() {
            let w = self.0[i] | other.0[i];
            self.0.set(i, w);
            i += 1;
        }
        proof! {
            assert forall|k: int| #[trigger] member(self.0@, k) == (member(before, k) || member(other.0@, k)) by {
                if 0 <= k < 64 * self.0.len() {
                    lemma_bit_or(before[k / 64], other.0@[k / 64], (k % 64) as u64);
                }
            }
            assert(self@ =~= old(self)@.union(other@));
        }
    }

    /// The codes of the universe not in this set.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r.wf(),
            r@ == ISet::new(|k: int| 0 <= k < universe_size()).difference(self@),
    )]
    fn invert(&self) -> Self {
        let mut all = Self::all();
        proof_decl! { let ghost full = all.0@; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all.0.len() == full.len(),
                full.len() == self.0.len(),
                0 <= i <= all.0.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] all.0@[j] == full[j] & !self.0@[j],
                forall|j: int| i <= j < all.0.len() ==> #[trigger] all.0@[j] == full[j],
            decreases all.0.len() - i,
        ))]
        while i < all.0.len() {
            let w = all.0[i] & !self.0[i];
            all.0.set(i, w);
            i += 1;
        }
        proof! {
            assert forall|k: int| #[trigger] member(all.0@, k) == (member(full, k) && !member(self.0@, k)) by {
                if 0 <= k < 64 * all.0.len() {
                    lemma_bit_and_not(full[k / 64], self.0@[k / 64], (k % 64) as u64);
                }
            }
            assert(all@ =~= ISet::new(|k: int| 0 <= k < universe_size()).difference(self@));
        }
        all
    }

    /// The number of codes the set holds.
    #[verus_spec(r => requires self.wf(), ensures r == count(self.0@, universe_size() as int))]
    pub(crate) fn len(&self) -> usize {
        let mut n: usize = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= self.0.len(),
                n == count(self.0@, 64 * i),
                self.wf(),
            decreases self.0.len() - i,
        ))]
        while i < self.0.len() {
            let w = self.0[i];
            proof! {
                lemma_pop_bound(w, 64);
                assert(64 * i + 64 == 64 * (i + 1));
                lemma_count_word(self.0@, i as int, 64);
                lemma_count_ones(w);
                lemma_count_bound(self.0@, 64 * i + 64, universe_size() as int);
            }
            proof! {
                assert(pop(w, 64) == w.count_ones());
                assert(count(self.0@, 64 * (i + 1)) == n + w.count_ones());
            }
            n += w.count_ones() as usize;
            i += 1;
        }
        proof! {
            lemma_count_past(self.0@, universe_size() as int, 64 * i);
        }
        n
    }
}

impl CodeSet {
    /// Adds `code`. Every code an event names is one of `all_codes` (its
    /// union), so none is dropped; a name outside it changes nothing.
    fn insert(&mut self, code: &str) {
        if let Some(&i) = Universe::get().bits.get(code) {
            self.insert_index(i);
        }
    }
}

/// libsinsp's `ppm_event_codes` (`filter/ppm_codes.cpp`) with Falco's macro
/// resolution: the event codes a condition can match. `None` when a macro the
/// engine does not know is on the way, so the set cannot be told.
pub(crate) struct EventCodes<'a> {
    ctx: &'a Context,
    /// Each macro's condition, its lists expanded and parsed, once per
    /// analysis (`None`: unknown, or it does not parse); a condition names
    /// the same macros again and again (ADR 0014 §3).
    pub(crate) macros: std::collections::HashMap<String, Option<std::rc::Rc<expr::Expr>>>,
    /// The codes of each macro reached, by its name, sign and depth: the
    /// depth is in the key because the walk stops at 32 levels (ADR 0014
    /// §3).
    resolved: std::collections::HashMap<(String, bool, usize), Option<CodeSet>>,
}

thread_local! {
    /// The bundled catalog's macros, expanded and parsed, for a block that
    /// defines no lists and does not redefine the macro: they read the
    /// catalog only, so they are kept across analyses, bounded by it (ADR
    /// 0014 §3).
    static CATALOG_MACROS: std::cell::RefCell<
        std::collections::HashMap<&'static str, std::rc::Rc<expr::Expr>>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
}

impl<'a> EventCodes<'a> {
    pub(crate) fn new(ctx: &'a Context) -> Self {
        EventCodes {
            ctx,
            macros: std::collections::HashMap::new(),
            resolved: std::collections::HashMap::new(),
        }
    }

    pub(crate) fn names_to_codes(names: &[&str]) -> CodeSet {
        let catalog = Catalog::cached();
        let mut out = CodeSet::empty();
        for n in names {
            if let Some(codes) = catalog.event_codes(n) {
                for c in codes {
                    out.insert(c);
                }
            } else if catalog.syscalls.contains(*n)
                && let Some(generic) = catalog.event_codes("syscall")
            {
                for c in generic {
                    out.insert(c);
                }
            }
        }
        out
    }

    /// The parsed condition of macro `name`, read once.
    fn macro_ast(&mut self, name: &str) -> Option<std::rc::Rc<expr::Expr>> {
        if let Some(known) = self.macros.get(name) {
            return known.clone();
        }
        // A catalog macro the block leaves alone, with no block lists: the
        // catalog's own expansion, kept per thread.
        let shared = self.ctx.lists.is_empty()
            && self.ctx.list_order.is_empty()
            && !self.ctx.macros.contains_key(name);
        if shared && let Some((key, _)) = Catalog::cached().macros.get_key_value(name) {
            let key = key.as_str();
            // Found values only (§3): a catalog macro that does not parse is
            // parsed again, as an unknown name is looked up again.
            let kept = CATALOG_MACROS.with(|m| m.borrow().get(key).cloned());
            let ast = kept.or_else(|| {
                let parsed = self.parse_macro(name)?;
                CATALOG_MACROS.with(|m| m.borrow_mut().insert(key, std::rc::Rc::clone(&parsed)));
                Some(parsed)
            });
            self.macros.insert(name.to_owned(), ast.clone());
            return ast;
        }
        let ast = self.parse_macro(name);
        self.macros.insert(name.to_owned(), ast.clone());
        ast
    }

    /// Macro `name`'s condition, its lists expanded, parsed.
    fn parse_macro(&self, name: &str) -> Option<std::rc::Rc<expr::Expr>> {
        self.ctx
            .macros
            .get(name)
            .cloned()
            .or_else(|| {
                Catalog::cached()
                    .macros
                    .get(name)
                    .map(|m| m.condition.clone())
            })
            .and_then(|condition| {
                let expanded = expand_lists(&condition, self.ctx);
                #[cfg(test)]
                MACRO_PARSES.set(MACRO_PARSES.get() + 1);
                crate::lower::parse_plain(expanded.text()).ok()
            })
            .map(std::rc::Rc::new)
    }

    pub(crate) fn codes(&mut self, e: &expr::Expr, negated: bool, depth: usize) -> Option<CodeSet> {
        use expr::Expr;
        if depth > 32 {
            return None;
        }
        Some(match e {
            Expr::And(children, _) | Expr::Or(children, _) => {
                let conjunction = matches!(e, Expr::And(..)) != negated;
                let mut acc = if conjunction {
                    CodeSet::all()
                } else {
                    CodeSet::empty()
                };
                for c in children {
                    let s = self.codes(c, negated, depth + 1)?;
                    if conjunction {
                        acc.intersect(&s);
                    } else {
                        acc.unite(&s);
                    }
                }
                acc
            }
            Expr::Not(child, _) => self.codes(child, !negated, depth + 1)?,
            Expr::Identifier(name, _) => {
                let key = (name.clone(), negated, depth);
                if let Some(known) = self.resolved.get(&key) {
                    return known.clone();
                }
                #[cfg(test)]
                MACRO_RESOLUTIONS.set(MACRO_RESOLUTIONS.get() + 1);
                let ast = self.macro_ast(name)?;
                let codes = self.codes(&ast, negated, depth + 1);
                self.resolved.insert(key, codes.clone());
                codes?
            }
            Expr::Binary {
                left, op, right, ..
            } => {
                let evttype = matches!(&**left, Expr::Field { name, arg: None, .. } if name == "evt.type" || name == "syscall.type");
                if evttype && matches!(op.as_str(), "==" | "=" | "!=" | "in") {
                    let names: Vec<&str> = match &**right {
                        Expr::Value(v, _) => vec![v.as_str()],
                        Expr::List(values, _) => values.iter().map(|(v, _)| v.as_str()).collect(),
                        _ => return Some(CodeSet::all()),
                    };
                    let mut set = Self::names_to_codes(&names);
                    if op == "!=" {
                        set = set.invert();
                    }
                    if negated {
                        set = set.invert();
                    }
                    set
                } else if let Some(known) = evt_num_invariant(left, op, right) {
                    let set = if known {
                        CodeSet::all()
                    } else {
                        CodeSet::empty()
                    };
                    if negated { set.invert() } else { set }
                } else {
                    CodeSet::all()
                }
            }
            _ => CodeSet::all(),
        })
    }
}

#[cfg(test)]
thread_local! {
    /// The macro conditions parsed to resolve event codes on this thread.
    pub(crate) static MACRO_PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The macros resolved to codes on this thread (not served by the memo).
    pub(crate) static MACRO_RESOLUTIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

// What a comparison of `evt.num`, which starts at 1, with a constant says
// for every event, proved with Verus (#2641). The field and operator match
// stays in `evt_num_invariant`. A normal build erases the specs and proofs.
/// A comparison operator on `evt.num`.
#[verus_verify]
#[derive(Clone, Copy)]
enum Cmp {
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
}

/// `evt.num op n` for every event number (1 and up): `Some(b)` when it is
/// `b` whatever the event, `None` when it depends on the event.
#[verus_spec(r => ensures decides(op, 1, n as int, r))]
fn evt_num_decides(op: Cmp, n: u64) -> Option<bool> {
    let r = match op {
        Cmp::Eq if n == 0 => Some(false),
        Cmp::Ne if n == 0 => Some(true),
        Cmp::Lt if n <= 1 => Some(false),
        Cmp::Le if n == 0 => Some(false),
        Cmp::Gt if n == 0 => Some(true),
        Cmp::Ge if n <= 1 => Some(true),
        _ => None,
    };
    proof! {
        let n = n as int;
        if r is None {
            match op {
                Cmp::Eq | Cmp::Ne => assert(holds(op, n, n) != holds(op, n + 1, n)),
                Cmp::Lt | Cmp::Ge => assert(holds(op, 1, n) != holds(op, n, n)),
                Cmp::Le | Cmp::Gt => assert(holds(op, 1, n) != holds(op, n + 1, n)),
            }
        }
    }
    r
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether bit `i` of `w` is set.
pub(crate) open spec fn bit(w: u64, i: int) -> bool {
    (w >> (i as u64)) & 1u64 == 1u64
}

/// Whether code `k` is in the set of words `w`: bit `k % 64` of word `k / 64`.
pub(crate) open spec fn member(w: Seq<u64>, k: int) -> bool {
    0 <= k < 64 * w.len() && bit(w[k / 64], k % 64)
}

/// The number of codes below `n` in the set of words `w`.
pub(crate) open spec fn count(w: Seq<u64>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        count(w, n - 1) + if member(w, n - 1) {
            1nat
        } else {
            0nat
        }
    }
}

/// The set bits of `w` below `j`.
pub(crate) open spec fn pop(w: u64, j: int) -> nat
    decreases j,
{
    if j <= 0 {
        0
    } else {
        pop(w, j - 1) + if bit(w, j - 1) {
            1nat
        } else {
            0nat
        }
    }
}

/// The 64-bit words that hold `size` codes.
pub(crate) open spec fn words_for(size: int) -> int {
    if size % 64 == 0 {
        size / 64
    } else {
        size / 64 + 1
    }
}

/// The number of event codes in the catalog: the universe every set lives in.
/// The number of event codes in the catalog (`Catalog::all_codes`): the
/// universe every set lives in, the same for the whole process.
pub(crate) uninterp spec fn universe_size() -> nat;

/// Setting bit `j` sets it and leaves every other bit as it was.
proof fn lemma_bit_or_shift(w: u64, j: u64, i: u64)
    requires
        j < 64,
        i < 64,
    ensures
        bit(w | (1u64 << j), i as int) == (bit(w, i as int) || i == j),
{
    assert(((w | (1u64 << j)) >> i) & 1u64 == 1u64 <==> (((w >> i) & 1u64 == 1u64) || i == j))
        by (bit_vector)
        requires
            j < 64,
            i < 64,
    ;
}

/// Bit `i` of `a & b` is set when it is in both.
proof fn lemma_bit_and(a: u64, b: u64, i: u64)
    requires
        i < 64,
    ensures
        bit(a & b, i as int) == (bit(a, i as int) && bit(b, i as int)),
{
    assert(((a & b) >> i) & 1u64 == 1u64 <==> (((a >> i) & 1u64 == 1u64) && ((b >> i) & 1u64
        == 1u64))) by (bit_vector)
        requires
            i < 64,
    ;
}

/// Bit `i` of `a | b` is set when it is in either.
proof fn lemma_bit_or(a: u64, b: u64, i: u64)
    requires
        i < 64,
    ensures
        bit(a | b, i as int) == (bit(a, i as int) || bit(b, i as int)),
{
    assert(((a | b) >> i) & 1u64 == 1u64 <==> (((a >> i) & 1u64 == 1u64) || ((b >> i) & 1u64
        == 1u64))) by (bit_vector)
        requires
            i < 64,
    ;
}

/// Bit `i` of `a & !b` is set when it is in `a` and not in `b`.
proof fn lemma_bit_and_not(a: u64, b: u64, i: u64)
    requires
        i < 64,
    ensures
        bit(a & !b, i as int) == (bit(a, i as int) && !bit(b, i as int)),
{
    assert(((a & !b) >> i) & 1u64 == 1u64 <==> (((a >> i) & 1u64 == 1u64) && !((b >> i) & 1u64
        == 1u64))) by (bit_vector)
        requires
            i < 64,
    ;
}

/// No bit of 0 is set.
proof fn lemma_bit_zero(i: u64)
    requires
        i < 64,
    ensures
        !bit(0, i as int),
{
    assert((0u64 >> i) & 1u64 != 1u64) by (bit_vector);
}

/// Bit `i + 1` of `w` is bit `i` of `w >> 1`.
proof fn lemma_bit_shift(w: u64, i: u64)
    requires
        i < 63,
    ensures
        bit(w, i + 1) == bit(w >> 1u64, i as int),
{
    assert(((w >> ((i + 1) as u64)) & 1u64 == 1u64) <==> (((w >> 1u64) >> i) & 1u64 == 1u64))
        by (bit_vector)
        requires
            i < 63,
    ;
}

/// The bits below `j + 1` are bit 0 and the bits of `w >> 1` below `j`.
proof fn lemma_pop_shift(w: u64, j: int)
    requires
        0 <= j < 64,
    ensures
        pop(w, j + 1) == (if bit(w, 0) {
            1nat
        } else {
            0nat
        }) + pop(w >> 1u64, j),
    decreases j,
{
    if j > 0 {
        lemma_pop_shift(w, j - 1);
        lemma_bit_shift(w, (j - 1) as u64);
        assert(pop(w, j + 1) == pop(w, j) + if bit(w, j) {
            1nat
        } else {
            0nat
        });
        assert(pop(w >> 1u64, j) == pop(w >> 1u64, j - 1) + if bit(w >> 1u64, j - 1) {
            1nat
        } else {
            0nat
        });
    } else {
        assert(pop(w, 1) == pop(w, 0) + if bit(w, 0) {
            1nat
        } else {
            0nat
        });
    }
}

/// 0 and 1 have their own value as their bit count.
proof fn lemma_pop_small(w: u64, j: int)
    requires
        w < 2,
        0 <= j <= 64,
    ensures
        pop(w, j) == if j == 0 {
            0
        } else {
            w as nat
        },
    decreases j,
{
    if j > 0 {
        lemma_pop_small(w, j - 1);
        let i = (j - 1) as u64;
        assert(((w >> i) & 1u64 == 1u64) <==> (i == 0 && w == 1)) by (bit_vector)
            requires
                w < 2,
                i < 64,
        ;
    }
}

/// At most `j` bits lie below `j`.
proof fn lemma_pop_bound(w: u64, j: int)
    ensures
        pop(w, j) <= if j < 0 {
            0
        } else {
            j
        },
    decreases j,
{
    if j > 0 {
        lemma_pop_bound(w, j - 1);
    }
}

/// `count_ones` counts the set bits.
proof fn lemma_count_ones(w: u64)
    ensures
        pop(w, 64) == nat_count_ones(w as nat),
    decreases w,
{
    if w < 2 {
        lemma_pop_small(w, 64);
    } else {
        lemma_pop_shift(w, 63);
        let h = w >> 1u64;
        assert(h < w && h as nat == (w as nat) / 2 && (bit(w, 0) <==> (w as nat) % 2 == 1) && (
        w as nat) % 2 <= 1 && !bit(h, 63)) by {
            assert(w >= 2 ==> (w >> 1u64) < w) by (bit_vector);
            assert((w >> 1u64) == w / 2) by (bit_vector);
            assert(((w >> 0u64) & 1u64 == 1u64) <==> (w % 2 == 1)) by (bit_vector);
            assert(((w >> 1u64) >> 63u64) & 1u64 != 1u64) by (bit_vector);
        }
        lemma_count_ones(h);
    }
}

/// Codes of word `i` below `64 * i + j` add that word's bits below `j`.
proof fn lemma_count_word(w: Seq<u64>, i: int, j: int)
    requires
        0 <= i < w.len(),
        0 <= j <= 64,
    ensures
        count(w, 64 * i + j) == count(w, 64 * i) + pop(w[i], j),
    decreases j,
{
    if j > 0 {
        lemma_count_word(w, i, j - 1);
        let k = 64 * i + j - 1;
        assert(k / 64 == i && k % 64 == j - 1) by (nonlinear_arith)
            requires
                k == 64 * i + j - 1,
                0 < j <= 64,
        ;
    }
}

/// At most `n` codes lie below `n`; none at or past `size` when no code is there.
proof fn lemma_count_bound(w: Seq<u64>, n: int, size: int)
    requires
        0 <= size,
        forall|k: int| #[trigger] member(w, k) ==> k < size,
    ensures
        count(w, n) <= if n < size {
            if n < 0 {
                0
            } else {
                n
            }
        } else {
            size
        },
    decreases n,
{
    if n > 0 {
        lemma_count_bound(w, n - 1, size);
    }
}

impl Universe {
    /// `full` holds exactly the codes `0..size`, in `words` words.
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.words == words_for(self.size as int)
        &&& self.full.len() == self.words
        &&& forall|k: int| #[trigger] member(self.full@, k) <==> 0 <= k < self.size
    }
}

impl CodeSet {
    /// The codes the set holds.
    pub(crate) open spec fn view(&self) -> ISet<int> {
        ISet::new(|k: int| member(self.0@, k))
    }

    /// A set of the universe: its words, and no code at or past its size.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& universe_size() <= usize::MAX
        &&& self.0.len() == words_for(universe_size() as int)
        &&& forall|k: int| #[trigger] member(self.0@, k) ==> k < universe_size()
    }
}

/// No code at or past `size`: the count stops growing there.
proof fn lemma_count_past(w: Seq<u64>, size: int, n: int)
    requires
        0 <= size <= n,
        forall|k: int| #[trigger] member(w, k) ==> k < size,
    ensures
        count(w, n) == count(w, size),
    decreases n - size,
{
    if n > size {
        lemma_count_past(w, size, n - 1);
    }
}

/// `a op b`, over the integers.
spec fn holds(op: Cmp, a: int, b: int) -> bool {
    match op {
        Cmp::Eq => a == b,
        Cmp::Ne => a != b,
        Cmp::Lt => a < b,
        Cmp::Gt => a > b,
        Cmp::Le => a <= b,
        Cmp::Ge => a >= b,
    }
}

/// Whether `r` tells `x op c` for every `x` at or above `min`: `Some(b)`
/// when the comparison is `b` for every one of them, `None` when it holds
/// for one and fails for another.
spec fn decides(op: Cmp, min: int, c: int, r: Option<bool>) -> bool {
    match r {
        Some(b) => forall|x: int| x >= min ==> #[trigger] holds(op, x, c) == b,
        None => exists|x: int, y: int|
            x >= min && y >= min && #[trigger] holds(op, x, c) != #[trigger] holds(op, y, c),
    }
}

} // verus!

/// `evaluate_field_invariant`: `evt.num` starts at 1. `Some(true)` for a
/// tautology, `Some(false)` for an unsatisfiable check (`evt_num_decides`;
/// `in` is false for every event when each listed value's `=` is).
pub(crate) fn evt_num_invariant(left: &expr::Expr, op: &str, right: &expr::Expr) -> Option<bool> {
    use expr::Expr;
    if !matches!(left, Expr::Field { name, arg: None, .. } if name == "evt.num") {
        return None;
    }
    let num = |v: &str| v.parse::<u64>().ok();
    if op == "in" {
        let Expr::List(values, _) = right else {
            return None;
        };
        return values
            .iter()
            .all(|(v, _)| num(v).and_then(|n| evt_num_decides(Cmp::Eq, n)) == Some(false))
            .then_some(false);
    }
    let Expr::Value(v, _) = right else {
        return None;
    };
    let cmp = match op {
        "=" | "==" => Cmp::Eq,
        "!=" => Cmp::Ne,
        "<" => Cmp::Lt,
        "<=" => Cmp::Le,
        ">" => Cmp::Gt,
        ">=" => Cmp::Ge,
        _ => return None,
    };
    evt_num_decides(cmp, num(v)?)
}
