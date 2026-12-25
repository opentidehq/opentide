//! Verus: proved in #5173
//!
//! The names the warnings read: the operators of a filter kind, and what each kind's field
//! holds. A kind not named here gives no condition, so a new one is never misread.
#![expect(
    clippy::byte_char_slices,
    clippy::too_many_lines,
    reason = "Verus knows what an array of bytes holds, not a byte string; one test per name"
)]

use vstd::prelude::*;

use crate::filter::bytes_eq;
use crate::never::Op;

/// What a filter kind's field holds.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Holds {
    /// One value.
    One,
    /// A raw record path: only `isSet` is compared, and only for a plain path.
    Path,
    /// Kinds of its own, each a field.
    Parts,
    /// Address ranges: one value for `actor.IPCIDR` only.
    Range,
    /// Several values, or not known to hold one.
    Several,
}

/// The operator a name is.
#[verus_spec(r => ensures r == op_of(name@))]
pub(crate) fn op_named(name: &[u8]) -> Op {
    let k = [b'i', b's', b'S', b'e', b't'];
    proof! { assert(k@ =~= seq![105u8, 115u8, 83u8, 101u8, 116u8]); }
    if bytes_eq(name, &k) {
        return Op::IsSet;
    }
    let k = [b'e', b'q', b'u', b'a', b'l', b's'];
    proof! { assert(k@ =~= seq![101u8, 113u8, 117u8, 97u8, 108u8, 115u8]); }
    if bytes_eq(name, &k) {
        return Op::Equals;
    }
    let k = [b'n', b'o', b't', b'E', b'q', b'u', b'a', b'l', b's'];
    proof! { assert(k@ =~= seq![110u8, 111u8, 116u8, 69u8, 113u8, 117u8, 97u8, 108u8, 115u8]); }
    if bytes_eq(name, &k) {
        return Op::NotEquals;
    }
    let k = [b's', b't', b'a', b'r', b't', b's', b'W', b'i', b't', b'h'];
    proof! { assert(k@ =~= seq![115u8, 116u8, 97u8, 114u8, 116u8, 115u8, 87u8, 105u8, 116u8, 104u8]); }
    if bytes_eq(name, &k) {
        return Op::StartsWith;
    }
    let k = [
        b'd', b'o', b'e', b's', b'N', b'o', b't', b'S', b't', b'a', b'r', b't', b'W', b'i', b't',
        b'h',
    ];
    proof! { assert(k@ =~= seq![100u8, 111u8, 101u8, 115u8, 78u8, 111u8, 116u8, 83u8, 116u8, 97u8, 114u8, 116u8, 87u8, 105u8, 116u8, 104u8]); }
    if bytes_eq(name, &k) {
        return Op::NotStartsWith;
    }
    let k = [b'e', b'n', b'd', b's', b'W', b'i', b't', b'h'];
    proof! { assert(k@ =~= seq![101u8, 110u8, 100u8, 115u8, 87u8, 105u8, 116u8, 104u8]); }
    if bytes_eq(name, &k) {
        return Op::EndsWith;
    }
    let k = [
        b'd', b'o', b'e', b's', b'N', b'o', b't', b'E', b'n', b'd', b'W', b'i', b't', b'h',
    ];
    proof! { assert(k@ =~= seq![100u8, 111u8, 101u8, 115u8, 78u8, 111u8, 116u8, 69u8, 110u8, 100u8, 87u8, 105u8, 116u8, 104u8]); }
    if bytes_eq(name, &k) {
        return Op::NotEndsWith;
    }
    let k = [b'c', b'o', b'n', b't', b'a', b'i', b'n', b's'];
    proof! { assert(k@ =~= seq![99u8, 111u8, 110u8, 116u8, 97u8, 105u8, 110u8, 115u8]); }
    if bytes_eq(name, &k) {
        return Op::Contains;
    }
    let k = [
        b'd', b'o', b'e', b's', b'N', b'o', b't', b'C', b'o', b'n', b't', b'a', b'i', b'n',
    ];
    proof! { assert(k@ =~= seq![100u8, 111u8, 101u8, 115u8, 78u8, 111u8, 116u8, 67u8, 111u8, 110u8, 116u8, 97u8, 105u8, 110u8]); }
    if bytes_eq(name, &k) {
        return Op::NotContains;
    }
    let k = [
        b'c', b'o', b'n', b't', b'a', b'i', b'n', b's', b'A', b'l', b'l',
    ];
    proof! { assert(k@ =~= seq![99u8, 111u8, 110u8, 116u8, 97u8, 105u8, 110u8, 115u8, 65u8, 108u8, 108u8]); }
    if bytes_eq(name, &k) {
        return Op::ContainsAll;
    }
    let k = [b'i', b's', b'I', b'n', b'R', b'a', b'n', b'g', b'e'];
    proof! { assert(k@ =~= seq![105u8, 115u8, 73u8, 110u8, 82u8, 97u8, 110u8, 103u8, 101u8]); }
    if bytes_eq(name, &k) {
        return Op::InRange;
    }
    let k = [
        b'i', b's', b'N', b'o', b't', b'I', b'n', b'R', b'a', b'n', b'g', b'e',
    ];
    proof! { assert(k@ =~= seq![105u8, 115u8, 78u8, 111u8, 116u8, 73u8, 110u8, 82u8, 97u8, 110u8, 103u8, 101u8]); }
    if bytes_eq(name, &k) {
        return Op::NotInRange;
    }
    let k = [b'b', b'e', b'f', b'o', b'r', b'e'];
    proof! { assert(k@ =~= seq![98u8, 101u8, 102u8, 111u8, 114u8, 101u8]); }
    if bytes_eq(name, &k) {
        return Op::Before;
    }
    let k = [b'a', b'f', b't', b'e', b'r'];
    proof! { assert(k@ =~= seq![97u8, 102u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Op::After;
    }
    let k = [b'i', b'n', b'L', b'a', b's', b't'];
    proof! { assert(k@ =~= seq![105u8, 110u8, 76u8, 97u8, 115u8, 116u8]); }
    if bytes_eq(name, &k) {
        return Op::InLast;
    }
    let k = [b'b', b'e', b'f', b'o', b'r', b'e', b'L', b'a', b's', b't'];
    proof! { assert(k@ =~= seq![98u8, 101u8, 102u8, 111u8, 114u8, 101u8, 76u8, 97u8, 115u8, 116u8]); }
    if bytes_eq(name, &k) {
        return Op::BeforeLast;
    }
    let k = [
        b'g', b'r', b'e', b'a', b't', b'e', b'r', b'T', b'h', b'a', b'n',
    ];
    proof! { assert(k@ =~= seq![103u8, 114u8, 101u8, 97u8, 116u8, 101u8, 114u8, 84u8, 104u8, 97u8, 110u8]); }
    if bytes_eq(name, &k) {
        return Op::Greater;
    }
    let k = [b'l', b'e', b's', b's', b'T', b'h', b'a', b'n'];
    proof! { assert(k@ =~= seq![108u8, 101u8, 115u8, 115u8, 84u8, 104u8, 97u8, 110u8]); }
    if bytes_eq(name, &k) {
        return Op::Less;
    }
    let k = [b'p', b'a', b't', b'h'];
    proof! { assert(k@ =~= seq![112u8, 97u8, 116u8, 104u8]); }
    if bytes_eq(name, &k) {
        return Op::Path;
    }
    Op::Other
}

/// What a kind's field holds, by the kind's name; `Several` unless it is known to hold one
/// value: the string filters, the boolean, int, float and date-time filters, and the enum
/// filters of `equals` and `notEquals`. Of the ranges, only one key holds one.
#[verus_spec(r => ensures r == holds_of(name@))]
pub(crate) fn holds(name: &[u8]) -> Holds {
    // CloudEventStringFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'S', b't', b'r', b'i', b'n',
        b'g', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 83u8, 116u8, 114u8, 105u8, 110u8, 103u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CommonStringFilter
    let k = [
        b'C', b'o', b'm', b'm', b'o', b'n', b'S', b't', b'r', b'i', b'n', b'g', b'F', b'i', b'l',
        b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 111u8, 109u8, 109u8, 111u8, 110u8, 83u8, 116u8, 114u8, 105u8, 110u8, 103u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventBooleanFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'B', b'o', b'o', b'l', b'e',
        b'a', b'n', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 66u8, 111u8, 111u8, 108u8, 101u8, 97u8, 110u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventIntFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'I', b'n', b't', b'F', b'i',
        b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 73u8, 110u8, 116u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventFloatFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'F', b'l', b'o', b'a', b't',
        b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 70u8, 108u8, 111u8, 97u8, 116u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventDateTimeFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'D', b'a', b't', b'e', b'T',
        b'i', b'm', b'e', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 68u8, 97u8, 116u8, 101u8, 84u8, 105u8, 109u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CommonDateFilter
    let k = [
        b'C', b'o', b'm', b'm', b'o', b'n', b'D', b'a', b't', b'e', b'F', b'i', b'l', b't', b'e',
        b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 111u8, 109u8, 109u8, 111u8, 110u8, 68u8, 97u8, 116u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventOriginFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'O', b'r', b'i', b'g', b'i',
        b'n', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 79u8, 114u8, 105u8, 103u8, 105u8, 110u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventActorTypeFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'A', b'c', b't', b'o', b'r',
        b'T', b'y', b'p', b'e', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 65u8, 99u8, 116u8, 111u8, 114u8, 84u8, 121u8, 112u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventSeverityFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'S', b'e', b'v', b'e', b'r',
        b'i', b't', b'y', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 83u8, 101u8, 118u8, 101u8, 114u8, 105u8, 116u8, 121u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventStatusFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'S', b't', b'a', b't', b'u',
        b's', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 83u8, 116u8, 97u8, 116u8, 117u8, 115u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventKindFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'K', b'i', b'n', b'd', b'F',
        b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 75u8, 105u8, 110u8, 100u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventOperatingSystemFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'O', b'p', b'e', b'r', b'a',
        b't', b'i', b'n', b'g', b'S', b'y', b's', b't', b'e', b'm', b'F', b'i', b'l', b't', b'e',
        b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 79u8, 112u8, 101u8, 114u8, 97u8, 116u8, 105u8, 110u8, 103u8, 83u8, 121u8, 115u8, 116u8, 101u8, 109u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventErrorReasonFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'E', b'r', b'r', b'o', b'r',
        b'R', b'e', b'a', b's', b'o', b'n', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 69u8, 114u8, 114u8, 111u8, 114u8, 82u8, 101u8, 97u8, 115u8, 111u8, 110u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventKubernetesFlavorFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'K', b'u', b'b', b'e', b'r',
        b'n', b'e', b't', b'e', b's', b'F', b'l', b'a', b'v', b'o', b'r', b'F', b'i', b'l', b't',
        b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 75u8, 117u8, 98u8, 101u8, 114u8, 110u8, 101u8, 116u8, 101u8, 115u8, 70u8, 108u8, 97u8, 118u8, 111u8, 114u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventConnectionTypeFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'C', b'o', b'n', b'n', b'e',
        b'c', b't', b'i', b'o', b'n', b'T', b'y', b'p', b'e', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 67u8, 111u8, 110u8, 110u8, 101u8, 99u8, 116u8, 105u8, 111u8, 110u8, 84u8, 121u8, 112u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventNetworkConnectionProtocolFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'N', b'e', b't', b'w', b'o',
        b'r', b'k', b'C', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n', b'P', b'r', b'o',
        b't', b'o', b'c', b'o', b'l', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 78u8, 101u8, 116u8, 119u8, 111u8, 114u8, 107u8, 67u8, 111u8, 110u8, 110u8, 101u8, 99u8, 116u8, 105u8, 111u8, 110u8, 80u8, 114u8, 111u8, 116u8, 111u8, 99u8, 111u8, 108u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventConnectionRemoteProtocolFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'C', b'o', b'n', b'n', b'e',
        b'c', b't', b'i', b'o', b'n', b'R', b'e', b'm', b'o', b't', b'e', b'P', b'r', b'o', b't',
        b'o', b'c', b'o', b'l', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 67u8, 111u8, 110u8, 110u8, 101u8, 99u8, 116u8, 105u8, 111u8, 110u8, 82u8, 101u8, 109u8, 111u8, 116u8, 101u8, 80u8, 114u8, 111u8, 116u8, 111u8, 99u8, 111u8, 108u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventExecutionScopeTypeFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'E', b'x', b'e', b'c', b'u',
        b't', b'i', b'o', b'n', b'S', b'c', b'o', b'p', b'e', b'T', b'y', b'p', b'e', b'F', b'i',
        b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 69u8, 120u8, 101u8, 99u8, 117u8, 116u8, 105u8, 111u8, 110u8, 83u8, 99u8, 111u8, 112u8, 101u8, 84u8, 121u8, 112u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventIPReputationFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'I', b'P', b'R', b'e', b'p',
        b'u', b't', b'a', b't', b'i', b'o', b'n', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 73u8, 80u8, 82u8, 101u8, 112u8, 117u8, 116u8, 97u8, 116u8, 105u8, 111u8, 110u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventCICDScanResourceTypeFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'C', b'I', b'C', b'D', b'S',
        b'c', b'a', b'n', b'R', b'e', b's', b'o', b'u', b'r', b'c', b'e', b'T', b'y', b'p', b'e',
        b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 67u8, 73u8, 67u8, 68u8, 83u8, 99u8, 97u8, 110u8, 82u8, 101u8, 115u8, 111u8, 117u8, 114u8, 99u8, 101u8, 84u8, 121u8, 112u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventCICDScanStateFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'C', b'I', b'C', b'D', b'S',
        b'c', b'a', b'n', b'S', b't', b'a', b't', b'e', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 67u8, 73u8, 67u8, 68u8, 83u8, 99u8, 97u8, 110u8, 83u8, 116u8, 97u8, 116u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventCICDScanTriggerFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'C', b'I', b'C', b'D', b'S',
        b'c', b'a', b'n', b'T', b'r', b'i', b'g', b'g', b'e', b'r', b'F', b'i', b'l', b't', b'e',
        b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 67u8, 73u8, 67u8, 68u8, 83u8, 99u8, 97u8, 110u8, 84u8, 114u8, 105u8, 103u8, 103u8, 101u8, 114u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventCICDScanTypeFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'C', b'I', b'C', b'D', b'S',
        b'c', b'a', b'n', b'T', b'y', b'p', b'e', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 67u8, 73u8, 67u8, 68u8, 83u8, 99u8, 97u8, 110u8, 84u8, 121u8, 112u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventCICDScanVerdictFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'C', b'I', b'C', b'D', b'S',
        b'c', b'a', b'n', b'V', b'e', b'r', b'd', b'i', b'c', b't', b'F', b'i', b'l', b't', b'e',
        b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 67u8, 73u8, 67u8, 68u8, 83u8, 99u8, 97u8, 110u8, 86u8, 101u8, 114u8, 100u8, 105u8, 99u8, 116u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventRepositoryVisibilityFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'R', b'e', b'p', b'o', b's',
        b'i', b't', b'o', b'r', b'y', b'V', b'i', b's', b'i', b'b', b'i', b'l', b'i', b't', b'y',
        b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 82u8, 101u8, 112u8, 111u8, 115u8, 105u8, 116u8, 111u8, 114u8, 121u8, 86u8, 105u8, 115u8, 105u8, 98u8, 105u8, 108u8, 105u8, 116u8, 121u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventRuntimeSensorTypeFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'R', b'u', b'n', b't', b'i',
        b'm', b'e', b'S', b'e', b'n', b's', b'o', b'r', b'T', b'y', b'p', b'e', b'F', b'i', b'l',
        b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 82u8, 117u8, 110u8, 116u8, 105u8, 109u8, 101u8, 83u8, 101u8, 110u8, 115u8, 111u8, 114u8, 84u8, 121u8, 112u8, 101u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventRuntimeFileEventOperationFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'R', b'u', b'n', b't', b'i',
        b'm', b'e', b'F', b'i', b'l', b'e', b'E', b'v', b'e', b'n', b't', b'O', b'p', b'e', b'r',
        b'a', b't', b'i', b'o', b'n', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 82u8, 117u8, 110u8, 116u8, 105u8, 109u8, 101u8, 70u8, 105u8, 108u8, 101u8, 69u8, 118u8, 101u8, 110u8, 116u8, 79u8, 112u8, 101u8, 114u8, 97u8, 116u8, 105u8, 111u8, 110u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventRuntimeRegistryEventOperationFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'R', b'u', b'n', b't', b'i',
        b'm', b'e', b'R', b'e', b'g', b'i', b's', b't', b'r', b'y', b'E', b'v', b'e', b'n', b't',
        b'O', b'p', b'e', b'r', b'a', b't', b'i', b'o', b'n', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 82u8, 117u8, 110u8, 116u8, 105u8, 109u8, 101u8, 82u8, 101u8, 103u8, 105u8, 115u8, 116u8, 114u8, 121u8, 69u8, 118u8, 101u8, 110u8, 116u8, 79u8, 112u8, 101u8, 114u8, 97u8, 116u8, 105u8, 111u8, 110u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // NetworkConnectionEntityCloudProviderFilter
    let k = [
        b'N', b'e', b't', b'w', b'o', b'r', b'k', b'C', b'o', b'n', b'n', b'e', b'c', b't', b'i',
        b'o', b'n', b'E', b'n', b't', b'i', b't', b'y', b'C', b'l', b'o', b'u', b'd', b'P', b'r',
        b'o', b'v', b'i', b'd', b'e', b'r', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![78u8, 101u8, 116u8, 119u8, 111u8, 114u8, 107u8, 67u8, 111u8, 110u8, 110u8, 101u8, 99u8, 116u8, 105u8, 111u8, 110u8, 69u8, 110u8, 116u8, 105u8, 116u8, 121u8, 67u8, 108u8, 111u8, 117u8, 100u8, 80u8, 114u8, 111u8, 118u8, 105u8, 100u8, 101u8, 114u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::One;
    }
    // CloudEventIPCIDRFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'I', b'P', b'C', b'I', b'D',
        b'R', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 73u8, 80u8, 67u8, 73u8, 68u8, 82u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::Range;
    }
    // CloudEventJSONPathFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'J', b'S', b'O', b'N', b'P',
        b'a', b't', b'h', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 74u8, 83u8, 79u8, 78u8, 80u8, 97u8, 116u8, 104u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::Path;
    }
    // CloudEventStatusDetailsFilter
    let k = [
        b'C', b'l', b'o', b'u', b'd', b'E', b'v', b'e', b'n', b't', b'S', b't', b'a', b't', b'u',
        b's', b'D', b'e', b't', b'a', b'i', b'l', b's', b'F', b'i', b'l', b't', b'e', b'r',
    ];
    proof! { assert(k@ =~= seq![67u8, 108u8, 111u8, 117u8, 100u8, 69u8, 118u8, 101u8, 110u8, 116u8, 83u8, 116u8, 97u8, 116u8, 117u8, 115u8, 68u8, 101u8, 116u8, 97u8, 105u8, 108u8, 115u8, 70u8, 105u8, 108u8, 116u8, 101u8, 114u8]); }
    if bytes_eq(name, &k) {
        return Holds::Parts;
    }
    Holds::Several
}

verus! {

/// The operator a name is.
pub(crate) open spec fn op_of(name: Seq<u8>) -> Op {
    if name == seq![105u8, 115u8, 83u8, 101u8, 116u8] {
        Op::IsSet
    } else if name == seq![101u8, 113u8, 117u8, 97u8, 108u8, 115u8] {
        Op::Equals
    } else if name == seq![110u8, 111u8, 116u8, 69u8, 113u8, 117u8, 97u8, 108u8, 115u8] {
        Op::NotEquals
    } else if name == seq![115u8, 116u8, 97u8, 114u8, 116u8, 115u8, 87u8, 105u8, 116u8, 104u8] {
        Op::StartsWith
    } else if name == seq![
        100u8,
        111u8,
        101u8,
        115u8,
        78u8,
        111u8,
        116u8,
        83u8,
        116u8,
        97u8,
        114u8,
        116u8,
        87u8,
        105u8,
        116u8,
        104u8,
    ] {
        Op::NotStartsWith
    } else if name == seq![101u8, 110u8, 100u8, 115u8, 87u8, 105u8, 116u8, 104u8] {
        Op::EndsWith
    } else if name == seq![
        100u8,
        111u8,
        101u8,
        115u8,
        78u8,
        111u8,
        116u8,
        69u8,
        110u8,
        100u8,
        87u8,
        105u8,
        116u8,
        104u8,
    ] {
        Op::NotEndsWith
    } else if name == seq![99u8, 111u8, 110u8, 116u8, 97u8, 105u8, 110u8, 115u8] {
        Op::Contains
    } else if name == seq![
        100u8,
        111u8,
        101u8,
        115u8,
        78u8,
        111u8,
        116u8,
        67u8,
        111u8,
        110u8,
        116u8,
        97u8,
        105u8,
        110u8,
    ] {
        Op::NotContains
    } else if name == seq![
        99u8,
        111u8,
        110u8,
        116u8,
        97u8,
        105u8,
        110u8,
        115u8,
        65u8,
        108u8,
        108u8,
    ] {
        Op::ContainsAll
    } else if name == seq![105u8, 115u8, 73u8, 110u8, 82u8, 97u8, 110u8, 103u8, 101u8] {
        Op::InRange
    } else if name == seq![
        105u8,
        115u8,
        78u8,
        111u8,
        116u8,
        73u8,
        110u8,
        82u8,
        97u8,
        110u8,
        103u8,
        101u8,
    ] {
        Op::NotInRange
    } else if name == seq![98u8, 101u8, 102u8, 111u8, 114u8, 101u8] {
        Op::Before
    } else if name == seq![97u8, 102u8, 116u8, 101u8, 114u8] {
        Op::After
    } else if name == seq![105u8, 110u8, 76u8, 97u8, 115u8, 116u8] {
        Op::InLast
    } else if name == seq![98u8, 101u8, 102u8, 111u8, 114u8, 101u8, 76u8, 97u8, 115u8, 116u8] {
        Op::BeforeLast
    } else if name == seq![
        103u8,
        114u8,
        101u8,
        97u8,
        116u8,
        101u8,
        114u8,
        84u8,
        104u8,
        97u8,
        110u8,
    ] {
        Op::Greater
    } else if name == seq![108u8, 101u8, 115u8, 115u8, 84u8, 104u8, 97u8, 110u8] {
        Op::Less
    } else if name == seq![112u8, 97u8, 116u8, 104u8] {
        Op::Path
    } else {
        Op::Other
    }
}

/// What a kind's field holds.
pub(crate) open spec fn holds_of(name: Seq<u8>) -> Holds {
    if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        83u8,
        116u8,
        114u8,
        105u8,
        110u8,
        103u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventStringFilter
        Holds::One
    } else if name == seq![
        67u8,
        111u8,
        109u8,
        109u8,
        111u8,
        110u8,
        83u8,
        116u8,
        114u8,
        105u8,
        110u8,
        103u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CommonStringFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        66u8,
        111u8,
        111u8,
        108u8,
        101u8,
        97u8,
        110u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventBooleanFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        73u8,
        110u8,
        116u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventIntFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        70u8,
        108u8,
        111u8,
        97u8,
        116u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventFloatFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        68u8,
        97u8,
        116u8,
        101u8,
        84u8,
        105u8,
        109u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventDateTimeFilter
        Holds::One
    } else if name == seq![
        67u8,
        111u8,
        109u8,
        109u8,
        111u8,
        110u8,
        68u8,
        97u8,
        116u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CommonDateFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        79u8,
        114u8,
        105u8,
        103u8,
        105u8,
        110u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventOriginFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        65u8,
        99u8,
        116u8,
        111u8,
        114u8,
        84u8,
        121u8,
        112u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventActorTypeFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        83u8,
        101u8,
        118u8,
        101u8,
        114u8,
        105u8,
        116u8,
        121u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventSeverityFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        83u8,
        116u8,
        97u8,
        116u8,
        117u8,
        115u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventStatusFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        75u8,
        105u8,
        110u8,
        100u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventKindFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        79u8,
        112u8,
        101u8,
        114u8,
        97u8,
        116u8,
        105u8,
        110u8,
        103u8,
        83u8,
        121u8,
        115u8,
        116u8,
        101u8,
        109u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventOperatingSystemFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        69u8,
        114u8,
        114u8,
        111u8,
        114u8,
        82u8,
        101u8,
        97u8,
        115u8,
        111u8,
        110u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventErrorReasonFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        75u8,
        117u8,
        98u8,
        101u8,
        114u8,
        110u8,
        101u8,
        116u8,
        101u8,
        115u8,
        70u8,
        108u8,
        97u8,
        118u8,
        111u8,
        114u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventKubernetesFlavorFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        67u8,
        111u8,
        110u8,
        110u8,
        101u8,
        99u8,
        116u8,
        105u8,
        111u8,
        110u8,
        84u8,
        121u8,
        112u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventConnectionTypeFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        78u8,
        101u8,
        116u8,
        119u8,
        111u8,
        114u8,
        107u8,
        67u8,
        111u8,
        110u8,
        110u8,
        101u8,
        99u8,
        116u8,
        105u8,
        111u8,
        110u8,
        80u8,
        114u8,
        111u8,
        116u8,
        111u8,
        99u8,
        111u8,
        108u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventNetworkConnectionProtocolFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        67u8,
        111u8,
        110u8,
        110u8,
        101u8,
        99u8,
        116u8,
        105u8,
        111u8,
        110u8,
        82u8,
        101u8,
        109u8,
        111u8,
        116u8,
        101u8,
        80u8,
        114u8,
        111u8,
        116u8,
        111u8,
        99u8,
        111u8,
        108u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventConnectionRemoteProtocolFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        69u8,
        120u8,
        101u8,
        99u8,
        117u8,
        116u8,
        105u8,
        111u8,
        110u8,
        83u8,
        99u8,
        111u8,
        112u8,
        101u8,
        84u8,
        121u8,
        112u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventExecutionScopeTypeFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        73u8,
        80u8,
        82u8,
        101u8,
        112u8,
        117u8,
        116u8,
        97u8,
        116u8,
        105u8,
        111u8,
        110u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventIPReputationFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        67u8,
        73u8,
        67u8,
        68u8,
        83u8,
        99u8,
        97u8,
        110u8,
        82u8,
        101u8,
        115u8,
        111u8,
        117u8,
        114u8,
        99u8,
        101u8,
        84u8,
        121u8,
        112u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventCICDScanResourceTypeFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        67u8,
        73u8,
        67u8,
        68u8,
        83u8,
        99u8,
        97u8,
        110u8,
        83u8,
        116u8,
        97u8,
        116u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventCICDScanStateFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        67u8,
        73u8,
        67u8,
        68u8,
        83u8,
        99u8,
        97u8,
        110u8,
        84u8,
        114u8,
        105u8,
        103u8,
        103u8,
        101u8,
        114u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventCICDScanTriggerFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        67u8,
        73u8,
        67u8,
        68u8,
        83u8,
        99u8,
        97u8,
        110u8,
        84u8,
        121u8,
        112u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventCICDScanTypeFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        67u8,
        73u8,
        67u8,
        68u8,
        83u8,
        99u8,
        97u8,
        110u8,
        86u8,
        101u8,
        114u8,
        100u8,
        105u8,
        99u8,
        116u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventCICDScanVerdictFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        82u8,
        101u8,
        112u8,
        111u8,
        115u8,
        105u8,
        116u8,
        111u8,
        114u8,
        121u8,
        86u8,
        105u8,
        115u8,
        105u8,
        98u8,
        105u8,
        108u8,
        105u8,
        116u8,
        121u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventRepositoryVisibilityFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        82u8,
        117u8,
        110u8,
        116u8,
        105u8,
        109u8,
        101u8,
        83u8,
        101u8,
        110u8,
        115u8,
        111u8,
        114u8,
        84u8,
        121u8,
        112u8,
        101u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventRuntimeSensorTypeFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        82u8,
        117u8,
        110u8,
        116u8,
        105u8,
        109u8,
        101u8,
        70u8,
        105u8,
        108u8,
        101u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        79u8,
        112u8,
        101u8,
        114u8,
        97u8,
        116u8,
        105u8,
        111u8,
        110u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventRuntimeFileEventOperationFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        82u8,
        117u8,
        110u8,
        116u8,
        105u8,
        109u8,
        101u8,
        82u8,
        101u8,
        103u8,
        105u8,
        115u8,
        116u8,
        114u8,
        121u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        79u8,
        112u8,
        101u8,
        114u8,
        97u8,
        116u8,
        105u8,
        111u8,
        110u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventRuntimeRegistryEventOperationFilter
        Holds::One
    } else if name == seq![
        78u8,
        101u8,
        116u8,
        119u8,
        111u8,
        114u8,
        107u8,
        67u8,
        111u8,
        110u8,
        110u8,
        101u8,
        99u8,
        116u8,
        105u8,
        111u8,
        110u8,
        69u8,
        110u8,
        116u8,
        105u8,
        116u8,
        121u8,
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        80u8,
        114u8,
        111u8,
        118u8,
        105u8,
        100u8,
        101u8,
        114u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // NetworkConnectionEntityCloudProviderFilter
        Holds::One
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        73u8,
        80u8,
        67u8,
        73u8,
        68u8,
        82u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventIPCIDRFilter
        Holds::Range
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        74u8,
        83u8,
        79u8,
        78u8,
        80u8,
        97u8,
        116u8,
        104u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventJSONPathFilter
        Holds::Path
    } else if name == seq![
        67u8,
        108u8,
        111u8,
        117u8,
        100u8,
        69u8,
        118u8,
        101u8,
        110u8,
        116u8,
        83u8,
        116u8,
        97u8,
        116u8,
        117u8,
        115u8,
        68u8,
        101u8,
        116u8,
        97u8,
        105u8,
        108u8,
        115u8,
        70u8,
        105u8,
        108u8,
        116u8,
        101u8,
        114u8,
    ] {
        // CloudEventStatusDetailsFilter
        Holds::Parts
    } else {
        Holds::Several
    }
}

} // verus!
