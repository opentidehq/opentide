//! What a root, a logarithm or an angle costs (specs/mir.md, "In full": "what
//! it makes counts as steps too").
//!
//! The numbers are measured, in a release build, at arguments from the least
//! double to the greatest. Like the budget itself, nothing is proved about
//! them: no answer depends on them.

use vstd::prelude::*;

use crate::module::Function;
use crate::numeral::number;
use crate::value::Value;

/// The place of 1, as a double writes it.
#[verus_verify]
const ONE: u64 = 1023;

/// The place of a number's first binary digit, as a double writes it, or of 1
/// for 0, which needs no digits; `None` for what is no number.
// unproved(no-promise): a size, which only `price` reads
#[verus_spec]
fn place(of: &Value) -> Option<u64> {
    match &number(of) {
        Some(Value::Int(n)) => {
            let size = if *n < 0 { !*n } else { *n };
            #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
            let free = u64::from((size as u64).leading_zeros());
            // 63 for 1, and the last digit is the place of 1.
            Some((ONE + 63).saturating_sub(free.min(63)))
        }
        Some(Value::Real(0)) => Some(ONE),
        Some(Value::Real(bits)) => Some((bits >> 52) & 0x7ff),
        _ => None,
    }
}

/// The least and the greatest place of a number, or of those in a list; `None`
/// where there is none.
// unproved(no-promise): sizes, which only `price` reads
#[verus_spec]
fn places(of: &Value) -> Option<(u64, u64)> {
    let Value::List(all) = of else {
        let at = place(of)?;
        return Some((at, at));
    };
    let mut found: Option<(u64, u64)> = None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if let Some(at) = place(&all[i]) {
            found = match found {
                Some((least, most)) => Some((least.min(at), most.max(at))),
                None => Some((at, at)),
            };
        }
        i += 1;
    }
    found
}

/// Whether a power is one of whole numbers alone, for one number or for each of
/// a list.
// unproved(no-promise): it only chooses between two prices
#[verus_spec]
fn is_whole(args: &Vec<Value>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        match &args[i] {
            Value::Int(n) if i == 0 || *n >= 0 => {}
            Value::List(all) => {
                let mut k: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= all@.len(),
                    decreases all@.len() - k,
                ))]
                while k < all.len() {
                    match &all[k] {
                        Value::Real(_) => return false,
                        Value::Int(n) if i > 0 && *n < 0 => return false,
                        _ => {}
                    }
                    k += 1;
                }
            }
            _ => return false,
        }
        i += 1;
    }
    true
}

/// The steps that one call takes, at the dearest of its arguments, when the
/// first bits settle it; `bounds::closer` adds what more bits take. `None` for
/// every other function.
// unproved(no-promise): measured times, which no answer depends on
#[verus_spec]
pub(crate) fn price(of: &Function, args: &Vec<Value>) -> Option<u64> {
    if !matches!(
        of,
        Function::Sqrt
            | Function::Sin
            | Function::Cos
            | Function::Tan
            | Function::Asin
            | Function::Acos
            | Function::Atan
            | Function::Atan2
            | Function::Exp
            | Function::Log { .. }
            | Function::Pow
    ) || args.is_empty()
    {
        return None;
    }
    let Some((least, most)) = places(&args[0]) else {
        // It is `missing`.
        return Some(1);
    };
    // How many digits stand before the point, or zeros behind it.
    let (above, below) = (most.saturating_sub(ONE), ONE.saturating_sub(least));
    let far = above.max(below);
    Some(match of {
        Function::Exp => 600,
        Function::Log { base: None } => (far / 2).saturating_add(550),
        Function::Log { base: Some(_) } => (far / 2).saturating_add(1500),
        Function::Pow if is_whole(args) => 1,
        Function::Pow => far.saturating_mul(2).saturating_add(1200),
        Function::Sqrt => above.saturating_mul(2).saturating_add(300),
        // As many squarings as digits, of numbers as long.
        Function::Sin | Function::Cos | Function::Tan => {
            (above.saturating_mul(above) / 3 * 2).saturating_add(900)
        }
        Function::Atan2 if args.len() > 1 => {
            let Some((low, high)) = places(&args[1]) else {
                return Some(1);
            };
            let apart = most.saturating_sub(low).max(high.saturating_sub(least));
            apart.saturating_mul(30).saturating_add(4500)
        }
        _ => far.saturating_mul(30).saturating_add(4000),
    })
}
