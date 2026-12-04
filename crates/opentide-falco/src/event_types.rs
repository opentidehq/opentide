//! The event types a syscall rule's condition can narrow to (Falco's
//! `LOAD_NO_EVTTYPE`): the set of event codes a condition admits, and the
//! evaluation of `evt.type`, `evt.num` and `syscall.type` comparisons over
//! them. A domain module of ADR 0017.

use crate::loader::expand_lists;
use crate::{Catalog, Context, expr};
use vstd::prelude::*;

/// A set of event codes, one bit per code of `Catalog::all_codes` (in its
/// order): the sets [`EventCodes`] intersects, unites and inverts at every
/// node of a condition. Sets of strings cloned the whole universe at each
/// leaf, most of a rule's analysis (ADR 0014 §1).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct CodeSet(pub(crate) Vec<u64>);

/// The universe of event codes, read once: each code's bit.
struct Universe {
    bits: std::collections::HashMap<&'static str, usize>,
    words: usize,
    /// Every code's bit set, built once.
    full: CodeSet,
}

impl Universe {
    fn get() -> &'static Universe {
        static UNIVERSE: std::sync::OnceLock<Universe> = std::sync::OnceLock::new();
        UNIVERSE.get_or_init(|| {
            let all = &Catalog::cached().all_codes;
            let words = all.len().div_ceil(64);
            let mut full = CodeSet(vec![0; words]);
            for i in 0..all.len() {
                full.0[i / 64] |= 1 << (i % 64);
            }
            Universe {
                bits: all
                    .iter()
                    .enumerate()
                    .map(|(i, c)| (c.as_str(), i))
                    .collect(),
                words,
                full,
            }
        })
    }
}

impl CodeSet {
    fn empty() -> Self {
        CodeSet(vec![0; Universe::get().words])
    }

    fn all() -> Self {
        Universe::get().full.clone()
    }

    /// Adds `code`. Every code an event names is one of `all_codes` (its
    /// union), so none is dropped.
    fn insert(&mut self, code: &str) {
        let bit = Universe::get().bits.get(code);
        debug_assert!(bit.is_some(), "event code `{code}` outside the catalog's");
        if let Some(&i) = bit {
            self.0[i / 64] |= 1 << (i % 64);
        }
    }

    fn intersect(&mut self, other: &Self) {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a &= b);
    }

    fn unite(&mut self, other: &Self) {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
    }

    /// The codes of the universe not in this set.
    fn invert(&self) -> Self {
        let mut all = Self::all();
        all.0.iter_mut().zip(&self.0).for_each(|(a, b)| *a &= !b);
        all
    }

    pub(crate) fn len(&self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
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
                crate::lower::parse_plain(&expanded.text).ok()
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
verus! {

/// A comparison operator on `evt.num`.
#[derive(Clone, Copy)]
enum Cmp {
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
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

/// `evt.num op n` for every event number (1 and up): `Some(b)` when it is
/// `b` whatever the event, `None` when it depends on the event.
fn evt_num_decides(op: Cmp, n: u64) -> (r: Option<bool>)
    ensures
        decides(op, 1, n as int, r),
{
    let r = match op {
        Cmp::Eq if n == 0 => Some(false),
        Cmp::Ne if n == 0 => Some(true),
        Cmp::Lt if n <= 1 => Some(false),
        Cmp::Le if n == 0 => Some(false),
        Cmp::Gt if n == 0 => Some(true),
        Cmp::Ge if n <= 1 => Some(true),
        _ => None,
    };
    proof {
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
