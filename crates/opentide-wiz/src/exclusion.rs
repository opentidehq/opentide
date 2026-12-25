//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md, Verification V3.
//!
//! Exclusions compiled into the rule's own filter tree. The one form of 1.0 is `cidr` on
//! `actor.IP`, written as the guarded `or` inside a top-level `and`:
//!
//! ```text
//! {"and": [<filters>, {"or": [{"actor": {"IP": {"isSet": false}}},
//!                             {"actor": {"IPCIDR": {"isNotInRange": [...]}}}]}]}
//! ```
//!
//! Wiz does not say what `isNotInRange` answers on an event with no address, so the meaning
//! of that leaf takes the answer as a parameter, and the theorem holds for both.

use vstd::prelude::*;

/// One condition of an exclusion entry.
#[verus_verify]
#[derive(Debug)]
pub struct Condition {
    /// The field.
    pub field: String,
    /// The operator.
    pub operator: String,
    /// Its values.
    pub values: Vec<String>,
}

/// One exclusion entry: it matches an event when every condition holds.
#[verus_verify]
#[derive(Debug)]
pub struct Entry {
    /// The conditions.
    pub conditions: Vec<Condition>,
}

/// A part of the compiled filter.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub enum Out {
    /// An object, its members in order.
    Object(Vec<(&'static str, Out)>),
    /// A list.
    List(Vec<Out>),
    /// A boolean.
    Bool(bool),
    /// A string.
    Text(String),
    /// The rule's own filters, written verbatim.
    Rule,
}

/// Why the entries cannot be compiled.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    /// `exclusion_unsupported`: a runtime rule takes no exclusion.
    Unsupported,
    /// `exclusion_operator_unsupported`: the entry at this position is not `cidr` on
    /// `actor.IP`, or has no condition or no network.
    Operator(usize),
}

impl Refusal {
    /// The code of the exclusions spec.
    #[must_use]
    pub fn code(self) -> &'static str {
        match self {
            Refusal::Unsupported => "exclusion_unsupported",
            Refusal::Operator(_) => "exclusion_operator_unsupported",
        }
    }
}

/// An object of one member.
#[verus_spec(r =>
    ensures
        r matches Out::Object(m) && m@ == seq![(key, value)],
)]
fn object(key: &'static str, value: Out) -> Out {
    let members = vec![(key, value)];
    proof! { assert(members@ =~= seq![(key, value)]); }
    Out::Object(members)
}

/// Whether two strings are the same.
#[verus_spec(r => ensures r == (a@ == b@))]
fn same_text(a: &str, b: &str) -> bool {
    a == b
}

/// Whether every condition of the entry is `cidr` on `actor.IP` with a network.
#[verus_spec(r => ensures r == supported(*entry))]
fn is_supported(entry: &Entry) -> bool {
    if entry.conditions.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= entry.conditions@.len(),
            forall|k: int| 0 <= k < i ==> supported_condition(#[trigger] entry.conditions@[k]),
        decreases entry.conditions@.len() - i,
    ))]
    while i < entry.conditions.len() {
        let c = &entry.conditions[i];
        if !same_text(c.field.as_str(), "actor.IP")
            || !same_text(c.operator.as_str(), "cidr")
            || c.values.is_empty()
        {
            return false;
        }
        i += 1;
    }
    true
}

/// `{"actor": {"IP": {"isSet": false}}}`.
#[verus_spec(r => ensures is_unset_leaf(r))]
fn unset_leaf() -> Out {
    object("actor", object("IP", object("isSet", Out::Bool(false))))
}

/// `{"actor": {"IPCIDR": {"isNotInRange": networks}}}`.
#[verus_spec(r => ensures is_range_leaf(r, networks@))]
fn range_leaf(networks: &[String]) -> Out {
    let mut list: Vec<Out> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= networks@.len(),
            list@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] list@[k] matches Out::Text(t) && t@ == networks@[k]@),
        decreases networks@.len() - i,
    ))]
    while i < networks.len() {
        list.push(Out::Text(networks[i].clone()));
        i += 1;
    }
    object(
        "actor",
        object("IPCIDR", object("isNotInRange", Out::List(list))),
    )
}

/// `{"or": [unset, range of each condition]}`: what one entry compiles to.
#[verus_spec(r => ensures is_guard(r, *entry))]
fn guard(entry: &Entry) -> Out {
    let mut leaves: Vec<Out> = Vec::new();
    leaves.push(unset_leaf());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= entry.conditions@.len(),
            leaves@.len() == 1 + i,
            is_unset_leaf(leaves@[0]),
            forall|k: int| 0 <= k < i ==> is_range_leaf(
                #[trigger] leaves@[k + 1],
                entry.conditions@[k].values@,
            ),
        decreases entry.conditions@.len() - i,
    ))]
    while i < entry.conditions.len() {
        leaves.push(range_leaf(entry.conditions[i].values.as_slice()));
        i += 1;
    }
    object("or", Out::List(leaves))
}

/// The compiled filter of an event rule with these exclusions, or why it cannot be
/// compiled. `has_filters` says whether the block has `filters`; `None` means the rule is
/// written with no filter.
#[verus_spec(r =>
    ensures
        r == Err::<Option<Out>, Refusal>(Refusal::Unsupported) <==> runtime && entries@.len() > 0,
        r matches Err(Refusal::Operator(p)) ==> !runtime && p < entries@.len() && !supported(entries@[p as int]),
        r matches Ok(out) ==> {
            &&& (!runtime || entries@.len() == 0)
            &&& forall|k: int| 0 <= k < entries@.len() ==> supported(#[trigger] entries@[k])
            &&& is_compiled(out, has_filters, entries@)
        },
)]
pub fn compile(
    runtime: bool,
    has_filters: bool,
    entries: &[Entry],
) -> Result<Option<Out>, Refusal> {
    if entries.is_empty() {
        return Ok(if has_filters { Some(Out::Rule) } else { None });
    }
    if runtime {
        return Err(Refusal::Unsupported);
    }
    let mut parts: Vec<Out> = Vec::new();
    if has_filters {
        parts.push(Out::Rule);
    }
    proof_decl! { let ghost head: int = parts@.len() as int; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= entries@.len(),
            !runtime,
            entries@.len() > 0,
            head == if has_filters { 1int } else { 0int },
            head == 1 ==> parts@[0] is Rule,
            parts@.len() == head + i,
            forall|k: int| 0 <= k < i ==> supported(#[trigger] entries@[k]),
            forall|j: int| head <= j < parts@.len() ==> is_guard(#[trigger] parts@[j], entries@[j - head]),
        decreases entries@.len() - i,
    ))]
    while i < entries.len() {
        if !is_supported(&entries[i]) {
            return Err(Refusal::Operator(i));
        }
        parts.push(guard(&entries[i]));
        i += 1;
    }
    let out = object("and", Out::List(parts));
    proof! { assert(is_compiled(Some(out), has_filters, entries@)); }
    Ok(Some(out))
}

verus! {

/// Every condition is `cidr` on `actor.IP` with a network, and there is one.
pub open spec fn supported(e: Entry) -> bool {
    e.conditions@.len() > 0 && forall|k: int|
        0 <= k < e.conditions@.len() ==> supported_condition(#[trigger] e.conditions@[k])
}

/// `cidr` on `actor.IP` with a network.
pub open spec fn supported_condition(c: Condition) -> bool {
    c.field@ == "actor.IP"@ && c.operator@ == "cidr"@ && c.values@.len() > 0
}

/// `{key: value}`, the value of the one member.
pub open spec fn member(n: Out, key: Seq<char>) -> Option<Out> {
    match n {
        Out::Object(m) => if m@.len() == 1 && m@[0].0@ == key {
            Some(m@[0].1)
        } else {
            None
        },
        _ => None,
    }
}

/// The value at `{"actor": {key: {op: value}}}`.
pub open spec fn actor_leaf(n: Out, key: Seq<char>, op: Seq<char>) -> Option<Out> {
    match member(n, "actor"@) {
        Some(a) => match member(a, key) {
            Some(k) => member(k, op),
            None => None,
        },
        None => None,
    }
}

/// `{"actor": {"IP": {"isSet": false}}}`.
pub open spec fn is_unset_leaf(n: Out) -> bool {
    actor_leaf(n, "IP"@, "isSet"@) == Some(Out::Bool(false))
}

/// The items of `{key: [...]}`'s value; none for anything else.
pub open spec fn list_of(n: Option<Out>) -> Seq<Out> {
    match n {
        Some(Out::List(l)) => l@,
        _ => Seq::empty(),
    }
}

/// The strings of a list.
pub open spec fn texts(n: Out) -> Seq<Seq<char>> {
    match n {
        Out::List(l) => l@.map_values(
            |t: Out|
                match t {
                    Out::Text(s) => s@,
                    _ => Seq::empty(),
                },
        ),
        _ => Seq::empty(),
    }
}

/// The strings of `values`.
pub open spec fn views(values: Seq<String>) -> Seq<Seq<char>> {
    values.map_values(|s: String| s@)
}

/// `{"actor": {"IPCIDR": {"isNotInRange": networks}}}`.
pub open spec fn is_range_leaf(n: Out, networks: Seq<String>) -> bool {
    actor_leaf(n, "IPCIDR"@, "isNotInRange"@) matches Some(v) && v is List && texts(v) =~= views(
        networks,
    )
}

/// The `or` of an entry.
pub open spec fn is_guard(n: Out, e: Entry) -> bool {
    member(n, "or"@) matches Some(Out::List(l)) && l@.len() == 1 + e.conditions@.len()
        && is_unset_leaf(l@[0]) && forall|k: int|
        0 <= k < e.conditions@.len() ==> is_range_leaf(
            #[trigger] l@[k + 1],
            e.conditions@[k].values@,
        )
}

/// The shape of the whole: the rule's filters first, when it has any, then one `or` per
/// entry, inside one `and`; with no entry, the rule's filters alone.
pub open spec fn is_compiled(out: Option<Out>, has_filters: bool, entries: Seq<Entry>) -> bool {
    let head: int = if has_filters {
        1
    } else {
        0
    };
    if entries.len() == 0 {
        out == if has_filters {
            Some(Out::Rule)
        } else {
            None
        }
    } else {
        out matches Some(o) && member(o, "and"@) matches Some(Out::List(parts)) && parts@.len()
            == head + entries.len() && (has_filters ==> parts@[0] is Rule) && forall|j: int|
            head <= j < parts@.len() ==> is_guard(#[trigger] parts@[j], entries[j - head])
    }
}

// ---- What the written tree means ----
/// An event, as far as an entry reads it: its address, or none.
pub struct Event {
    /// The address.
    pub ip: Option<int>,
}

/// Whether an address is in one of the networks: the entry's meaning and Wiz's.
pub uninterp spec fn in_range(ip: int, networks: Seq<Seq<char>>) -> bool;

/// What Wiz answers for a leaf of the compiled guard. `absent` is its answer for a range
/// test on an event with no address, which is not known.
pub open spec fn leaf_holds(n: Out, e: Event, absent: bool) -> bool {
    match actor_leaf(n, "IP"@, "isSet"@) {
        Some(Out::Bool(set)) => (e.ip is Some) == set,
        _ => match actor_leaf(n, "IPCIDR"@, "isNotInRange"@) {
            Some(v) => match e.ip {
                Some(ip) => !in_range(ip, texts(v)),
                None => absent,
            },
            None => false,
        },
    }
}

/// An `or` holds when one of its leaves does.
pub open spec fn or_holds(n: Out, e: Event, absent: bool) -> bool {
    member(n, "or"@) matches Some(Out::List(l)) && exists|i: int|
        0 <= i < l@.len() && leaf_holds(#[trigger] l@[i], e, absent)
}

/// Whether the written filter keeps the event; `rule` says whether the rule's own filters
/// keep it (true for a rule with none).
pub open spec fn keeps(out: Option<Out>, rule: bool, e: Event, absent: bool) -> bool {
    match out {
        None => true,
        Some(Out::Rule) => rule,
        Some(o) => member(o, "and"@) matches Some(Out::List(parts)) && forall|i: int|
            0 <= i < parts@.len() ==> match #[trigger] parts@[i] {
                Out::Rule => rule,
                part => or_holds(part, e, absent),
            },
    }
}

/// An entry matches an event when the event has an address in every condition's networks.
pub open spec fn matches_entry(entry: Entry, e: Event) -> bool {
    e.ip matches Some(ip) && forall|k: int|
        0 <= k < entry.conditions@.len() ==> in_range(
            ip,
            views((#[trigger] entry.conditions@[k]).values@),
        )
}

/// What the compiled filter must mean: the rule's filters keep the event and no entry
/// matches it.
pub open spec fn intended(rule: bool, entries: Seq<Entry>, e: Event) -> bool {
    rule && forall|k: int| 0 <= k < entries.len() ==> !matches_entry(#[trigger] entries[k], e)
}

proof fn lemma_names()
    ensures
        "IP"@ != "IPCIDR"@,
        "isSet"@ != "isNotInRange"@,
{
    reveal_strlit("IP");
    reveal_strlit("IPCIDR");
    reveal_strlit("isSet");
    reveal_strlit("isNotInRange");
}

proof fn lemma_guard(n: Out, entry: Entry, e: Event, absent: bool)
    requires
        is_guard(n, entry),
    ensures
        !(n is Rule),
        or_holds(n, e, absent) <==> !matches_entry(entry, e),
{
    lemma_names();
    let l = list_of(member(n, "or"@));
    let c = entry.conditions@;
    assert forall|k: int| 0 <= k < c.len() implies leaf_holds(#[trigger] l[k + 1], e, absent)
        == match e.ip {
        Some(ip) => !in_range(ip, views(c[k].values@)),
        None => absent,
    } by {
        let leaf = l[k + 1];
        assert(is_range_leaf(leaf, c[k].values@));
        assert(member(member(leaf, "actor"@)->Some_0, "IP"@) is None);
    }
    assert(leaf_holds(l[0], e, absent) == (e.ip is None));
    if or_holds(n, e, absent) && matches_entry(entry, e) {
        let i = choose|i: int| 0 <= i < l.len() && leaf_holds(#[trigger] l[i], e, absent);
        assert(i != 0);
        assert(leaf_holds(l[(i - 1) + 1], e, absent));
        assert(in_range(e.ip->Some_0, views(c[i - 1].values@)));
    }
    if !matches_entry(entry, e) {
        if e.ip is None {
            assert(leaf_holds(l[0], e, absent));
        } else {
            let k = choose|k: int|
                0 <= k < c.len() && !in_range(e.ip->Some_0, views((#[trigger] c[k]).values@));
            assert(leaf_holds(l[k + 1], e, absent));
        }
    }
}

/// V3: "for every event and whichever way Wiz answers a range test on an event with no
/// address, the compiled filter keeps an event exactly when the rule's filter keeps it and
/// no entry matches it."
pub proof fn theorem_exclude(
    out: Option<Out>,
    has_filters: bool,
    entries: Seq<Entry>,
    rule: bool,
    e: Event,
    absent: bool,
)
    requires
        is_compiled(out, has_filters, entries),
        !has_filters ==> rule,
    ensures
        keeps(out, rule, e, absent) == intended(rule, entries, e),
{
    lemma_names();
    let head: int = if has_filters {
        1
    } else {
        0
    };
    if entries.len() > 0 {
        let o = out->Some_0;
        let parts = list_of(member(o, "and"@));
        assert(!(o is Rule));
        assert forall|j: int| head <= j < parts.len() implies !(#[trigger] parts[j] is Rule) && (
        or_holds(parts[j], e, absent) <==> !matches_entry(entries[j - head], e)) by {
            lemma_guard(parts[j], entries[j - head], e, absent);
        }
        if keeps(out, rule, e, absent) {
            assert(rule) by {
                if has_filters {
                    assert(parts[0] is Rule);
                }
            }
            assert forall|k: int| 0 <= k < entries.len() implies !matches_entry(
                #[trigger] entries[k],
                e,
            ) by {
                let j = head + k;
                assert(!(parts[j] is Rule));
                assert(or_holds(parts[j], e, absent));
            }
        }
        if intended(rule, entries, e) {
            assert forall|i: int| 0 <= i < parts.len() implies match #[trigger] parts[i] {
                Out::Rule => rule,
                part => or_holds(part, e, absent),
            } by {
                if i >= head {
                    assert(!matches_entry(entries[i - head], e));
                }
            }
        }
    }
}

} // verus!
