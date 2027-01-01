//! `CIDR_MATCH`: whether an address is in one of some networks.
//!
//! An event may hold an IPv4 address as the IPv6 one that it maps to, which Elasticsearch
//! keeps as the IPv4 one. So the lowering asks of more networks than the query writes
//! ([`blocks_of`]), and the theorem is about addresses of which the two say the same
//! ([`agrees_networks`]): every address but one that is written so, and, where the query writes
//! a network of IPv6 that has addresses of IPv4 (`::/0`, `::ffff:0:0/96`), every address but
//! those of IPv4.

#[cfg(verus_keep_ghost)]
use opentide_esql::reading::Call;
use opentide_esql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::call::{row_holding, rows};
#[cfg(verus_keep_ghost)]
use super::call_proof::{
    args_worth, calls_scalar, gives_scalars, lemma_args_worth, reads_event, row_unwraps, row_worth,
};
use super::expr::{Lower, Stands, constant};
#[cfg(verus_keep_ghost)]
use super::expr_proof::lemma_bare_plain;
#[cfg(verus_keep_ghost)]
use super::fits::{
    all_proved, bare, calls, cols_of, covered, everywhere, fits, gives_box, gives_each, gives_expr,
    keeps, shaped, steady, text_of, typed, written_only,
};
#[cfg(verus_keep_ghost)]
use super::fits_call::{plain_function, row_for};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_call_value;
use super::value::{Ty, Val};
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::texts::address::{addressed, as_own, every_ipv4};
#[cfg(verus_keep_ghost)]
use crate::texts::address::{has_every_ipv4_in, own_address};
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{row_truth, stays_truth, stays_worth};

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

/// The network of IPv6 that a network of IPv4 maps to, as [`mapped_block`] writes it.
pub uninterp spec fn block_mapped(own: Text) -> Option<Text>;

/// What the lowering asks for a network that the query writes: the network; every address of
/// IPv4 where the network has them all; and, of IPv4, the network of IPv6 that it maps to.
pub open spec fn blocks_of(own: Text) -> Seq<Value> {
    let every = if has_every_ipv4_in(own) {
        seq![Value::Str("0.0.0.0/0"@)]
    } else {
        Seq::empty()
    };
    let mapped = match block_mapped(own) {
        Some(block) => seq![Value::Str(block)],
        None => Seq::empty(),
    };
    every + mapped + seq![Value::Str(own)]
}

/// The first `n` arguments of `CIDR_MATCH` with those networks, `texts` the ones that the query
/// writes out.
pub open spec fn networks_of(texts: Seq<Option<Text>>, vs: Seq<Value>, n: nat) -> Seq<Value>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else if n == 1 {
        seq![vs[0]]
    } else {
        networks_of(texts, vs, (n - 1) as nat) + match texts[n - 1] {
            Some(text) => blocks_of(own_address(text)),
            None => seq![vs[n - 1]],
        }
    }
}

/// Whether a call is of `CIDR_MATCH` with a network.
pub open spec fn asks_networks(name: Text, args: nat) -> bool {
    name == "cidr_match"@ && args > 1
}

/// What the proof of `CIDR_MATCH` takes of the address: it is in one of the networks that the
/// query writes exactly when it is in one of those that the lowering asks for. An address that
/// an event writes as `::ffff:10.0.0.1` is left out: the engine keeps it as `10.0.0.1`, which
/// the lowering says and the row that the meaning reads does not. So is an address of IPv4
/// where the query writes a network of IPv6 around it (`::/0`), for the same reason. And the engine that is asked
/// for the function itself, for a network that only it reads (`fe80::1%eth0`), answers what
/// the row gives.
#[verifier::opaque]
pub(super) open spec fn agrees_networks(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (asks_networks(c.name@, c.args@.len()) ==> {
        let n = c.args@.len();
        let vs = meaning::values_to(q, of, n);
        let t = meaning::row_of("function"@, c.name@);
        let texts = c.args@.map_values(|x: Expr| meaning::text_literal(x));
        &&& row_truth(q.env, q.own, q.now, t, networks_of(texts, vs, n)) == row_truth(
            q.env,
            q.own,
            q.now,
            t,
            vs,
        )
        &&& !meaning::computes_network(c.args@) ==> answer(q.env, meaning::upper(c.name@), vs)
            == meaning::value(q, of)
    })
}

/// Whether no network of a `CIDR_MATCH` is a null that the query knows: the lowering gives a
/// null of no type for it.
#[verifier::opaque]
pub(super) open spec fn agrees_network_types(cols: meaning::Columns, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (asks_networks(c.name@, c.args@.len()) ==> forall|i: int|
        0 <= i < c.args@.len() ==> !(meaning::type_of(cols, #[trigger] c.args@[i]) is Null))
}

/// What the meaning makes of the call, with networks that the query writes.
#[verifier::spinoff_prover]
proof fn lemma_networks_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        asks_networks(c.name@, c.args@.len()),
        plain_function(c.name@),
        !meaning::computes_network(c.args@),
    ensures
        meaning::value(q, of) == meaning::as_value(
            row_truth(
                q.env,
                q.own,
                q.now,
                meaning::row_of("function"@, c.name@),
                meaning::values_to(q, of, c.args@.len()),
            ),
        ),
{
    lemma_cidr();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// What the meaning makes of the call with a network that the query computes.
#[verifier::spinoff_prover]
proof fn lemma_networks_asked(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        asks_networks(c.name@, c.args@.len()),
        meaning::computes_network(c.args@),
    ensures
        meaning::value(q, of) == answer(
            q.env,
            meaning::upper(c.name@),
            meaning::values_to(q, of, c.args@.len()),
        ),
{
    lemma_cidr();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// The name in the meaning: a function with a row, whose type is a truth value.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_cidr()
    ensures
        meaning::has_row("cidr_match"@),
        super::fits_call::pending_name("cidr_match"@),
        "cidr_match"@.len() > 0 && "cidr_match"@[0] != '?',
        "cidr_match"@ != "case"@,
        !meaning::is_full_text("cidr_match"@),
        !meaning::rounds("cidr_match"@),
        !meaning::clamps("cidr_match"@),
        "cidr_match"@ != "mv_min"@ && "cidr_match"@ != "mv_max"@ && "cidr_match"@ != "abs"@
            && "cidr_match"@ != "mv_sum"@ && "cidr_match"@ != "coalesce"@,
        forall|each: bool, gives: Ty| #[trigger] meaning::call_single("cidr_match"@, each, gives),
        forall|types: Seq<Ty>| #[trigger] meaning::call_of("cidr_match"@, types) is Bool,
{
    reveal_strlit("round");
    reveal_strlit("abs");
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("greatest");
    reveal_strlit("least");
    reveal_strlit("coalesce");
    reveal_strlit("mv_append");
    reveal_strlit("mv_dedupe");
    reveal_strlit("mv_intersection");
    reveal_strlit("mv_difference");
    reveal_strlit("mv_union");
    reveal_strlit("mv_first");
    reveal_strlit("mv_last");
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("mv_sort");
    reveal_strlit("mv_slice");
    reveal_strlit("mv_sum");
    reveal_strlit("to_counter");
    reveal_strlit("to_gauge");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("cos");
    reveal_strlit("sin");
    reveal_strlit("tan");
    reveal_strlit("exp");
    reveal_strlit("atan2");
    reveal_strlit("sqrt");
    reveal_strlit("pow");
    reveal_strlit("log");
    reveal_strlit("log10");
    reveal_strlit("signum");
    reveal_strlit("e");
    reveal_strlit("pi");
    reveal_strlit("tau");
    reveal_strlit("mv_avg");
    reveal_strlit("to_double");
    reveal_strlit("acosh");
    reveal_strlit("asinh");
    reveal_strlit("atanh");
    reveal_strlit("cosh");
    reveal_strlit("sinh");
    reveal_strlit("tanh");
    reveal_strlit("cbrt");
    reveal_strlit("hypot");
    reveal_strlit("scalb");
    reveal_strlit("to_degrees");
    reveal_strlit("to_radians");
    reveal_strlit("concat");
    reveal_strlit("left");
    reveal_strlit("right");
    reveal_strlit("substring");
    reveal_strlit("trim");
    reveal_strlit("ltrim");
    reveal_strlit("rtrim");
    reveal_strlit("replace");
    reveal_strlit("split");
    reveal_strlit("to_lower");
    reveal_strlit("to_upper");
    reveal_strlit("url_decode");
    reveal_strlit("from_base64");
    reveal_strlit("reverse");
    reveal_strlit("hash");
    reveal_strlit("md5");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("repeat");
    reveal_strlit("space");
    reveal_strlit("to_base64");
    reveal_strlit("url_encode");
    reveal_strlit("url_encode_component");
    reveal_strlit("json_extract");
    reveal_strlit("chunk");
    reveal_strlit("field_extract");
    reveal_strlit("date_format");
    reveal_strlit("day_name");
    reveal_strlit("month_name");
    reveal_strlit("mv_concat");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("length");
    reveal_strlit("byte_length");
    reveal_strlit("bit_length");
    reveal_strlit("locate");
    reveal_strlit("date_diff");
    reveal_strlit("mv_count");
    reveal_strlit("to_integer");
    reveal_strlit("date_extract");
    reveal_strlit("to_long");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("contains");
    reveal_strlit("starts_with");
    reveal_strlit("ends_with");
    reveal_strlit("cidr_match");
    reveal_strlit("mv_contains");
    reveal_strlit("mv_intersects");
    reveal_strlit("to_boolean");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("kql");
    reveal_strlit("qstr");
    reveal_strlit("now");
    reveal_strlit("date_parse");
    reveal_strlit("to_datetime");
    reveal_strlit("tbucket");
    reveal_strlit("date_trunc");
    reveal_strlit("bucket");
    reveal_strlit("to_ip");
    reveal_strlit("to_version");
    reveal_strlit("to_dateperiod");
    reveal_strlit("to_timeduration");
    reveal_strlit("to_dense_vector");
    reveal_strlit("to_aggregate_metric_double");
    reveal_strlit("to_exponential_histogram");
    reveal_strlit("to_tdigest");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_strlit("case");
    reveal_strlit("to_date_nanos");
}

/// The value and the truth of the call, from what was made of the networks.
#[verifier::spinoff_prover]
proof fn lemma_networks(
    l: Lower<'_>,
    r: Val,
    args: Seq<Expr>,
    given: Seq<Val>,
    asked: Seq<Val>,
    stands: Stands,
)
    requires
        asks_networks("cidr_match"@, args.len()),
        plain_function("cidr_match"@),
        !meaning::computes_network(args),
        gives_each(l, given, args, stands),
        forall|i: int| 0 <= i < args.len() ==> !written_only(#[trigger] args[i]),
        forall|w: World, at: Scope, vs: Seq<Value>| #[trigger]
            args_worth(w, given, at, vs) ==> args_worth(
                w,
                asked,
                at,
                networks_of(given.map_values(|x: Val| text_of(x)), vs, given.len()),
            ),
        row_worth(row_for("cidr_match"@)->0, asked, r.term),
        row_unwraps(row_for("cidr_match"@)->0, asked, r.term),
        plainly(r.term.formal()),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
        r.ty is Bool,
    ensures
        gives_scalars(l, r, "cidr_match"@, args, stands),
{
    let name = "cidr_match"@;
    let n = args.len();
    lemma_cidr();
    let cols = cols_of(l.env);
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        assert(!written_only(of));
        if l.aggs is None && typed(cols, of) {
            reveal_with_fuel(meaning::type_of, 1);
            reveal_with_fuel(meaning::single, 1);
            assert(shaped(cols, r, of));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            #![trigger fits(l, q, w, at), meaning::value(q, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            let vs = meaning::values_to(q, of, n);
            let t = meaning::row_of("function"@, name);
            let asks = networks_of(given.map_values(|x: Val| text_of(x)), vs, n);
            &&& args_worth(w, asked, at, asks)
            &&& meaning::value(q, of) == meaning::as_value(row_truth(q.env, q.own, q.now, t, asks))
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& !(meaning::value(q, of) is List)
        } by {
            let vs = meaning::values_to(q, of, n);
            assert(agrees_networks(q, of) && typed(q.cols, of)) by {
                reveal_with_fuel(everywhere, 1);
            }
            reveal(agrees_networks);
            lemma_networks_meant(q, of, c);
            lemma_args_worth(l, of, c, given, stands, q, w, at);
            assert(given.map_values(|x: Val| text_of(x)) =~= c.args@.map_values(
                |x: Expr| meaning::text_literal(x),
            )) by {
                assert forall|i: int| 0 <= i < n implies text_of(#[trigger] given[i])
                    == meaning::text_literal(c.args@[i]) by {
                    assert(gives_expr(l, given[i], args[i], stands));
                    assert(typed(cols, c.args@[i])) by {
                        reveal_with_fuel(everywhere, 1);
                    }
                }
            }
        }
        assert(bare(l, r, of, stands)) by {
            reveal(bare);
            assert forall|p: Predicate, q: Asked, w: World, at: Scope|
                #![trigger stays_truth(w, p, at, meaning::as_truth(meaning::value(q, of)))]
                get(r.term.formal(), "bool"@) == Some(p.formal()) && fits(l, q, w, at) && covered(
                    q,
                    stands.choosing,
                    of,
                ) && steady(q, stands, of) implies stays_truth(
                w,
                p,
                at,
                meaning::as_truth(meaning::value(q, of)),
            ) by {
                let asks = networks_of(
                    given.map_values(|x: Val| text_of(x)),
                    meaning::values_to(q, of, n),
                    n,
                );
                let truth = row_truth(
                    q.env,
                    q.own,
                    q.now,
                    meaning::row_of("function"@, name),
                    asks,
                );
                assert(args_worth(w, asked, at, asks));
                meaning::lemma_truth_of_value(truth);
                assert(stays_truth(w, p, at, truth));
            }
        }
    }
}

/// The function reads its arguments alone.
pub(super) proof fn lemma_cidr_events()
    ensures
        !reads_event("cidr_match"@),
{
    reveal_strlit("cidr_match");
    reveal_strlit("kql");
    reveal_strlit("qstr");
    reveal_strlit("tbucket");
}

/// The engine that is asked for the function, for a network that only it reads.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_networks_box(
    l: Lower<'_>,
    made: Val,
    r: Val,
    args: Seq<Expr>,
    stands: Stands,
)
    requires
        asks_networks("cidr_match"@, args.len()),
        gives_box(l, made, "cidr_match"@, args, stands),
        get(made.term.formal(), "const"@) is None,
        get(made.term.formal(), "field"@) is None,
        get(made.term.formal(), "bool"@) is None,
        r.term == made.term,
        r.ty is Bool,
        !r.one,
    ensures
        gives_scalars(l, r, "cidr_match"@, args, stands),
{
    lemma_cidr();
    let cols = cols_of(l.env);
    assert forall|of: Expr| #[trigger] calls_scalar(of, "cidr_match"@, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        assert(calls(of, "cidr_match"@, args));
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
                q,
                stands,
                of,
            ) implies stays_worth(w, r.term, at, meaning::value(q, of)) by {
            assert(agrees_networks(q, of)) by {
                reveal_with_fuel(everywhere, 1);
            }
            reveal(agrees_networks);
            if meaning::computes_network(args) {
                let c = match of.says {
                    Says::Call(c) => c,
                    _ => arbitrary(),
                };
                lemma_networks_asked(q, of, c);
            }
        }
        if l.aggs is None && typed(cols, of) {
            reveal_with_fuel(meaning::type_of, 1);
            assert(shaped(cols, r, of));
        }
        lemma_bare_plain(l, r, of, stands);
    }
}

/// A network that is a null leaves nothing that is typed.
#[verifier::spinoff_prover]
proof fn lemma_network_null(
    l: Lower<'_>,
    r: Val,
    args: Seq<Expr>,
    given: Seq<Val>,
    i: int,
    stands: Stands,
)
    requires
        asks_networks("cidr_match"@, args.len()),
        gives_each(l, given, args, stands),
        0 <= i < args.len(),
        !written_only(args[i]),
        given[i].ty is Null,
        plainly(r.term.formal()),
    ensures
        gives_scalars(l, r, "cidr_match"@, args, stands),
{
    let cols = cols_of(l.env);
    reveal(bare);
    assert forall|of: Expr| #[trigger]
        calls_scalar(of, "cidr_match"@, args) && l.aggs is None implies !typed(cols, of) by {
        if typed(cols, of) {
            let c = match of.says {
                Says::Call(c) => c,
                _ => arbitrary(),
            };
            assert(typed(cols, c.args@[i]) && agrees_network_types(cols, of)) by {
                reveal_with_fuel(everywhere, 1);
            }
            assert(gives_expr(l, given[i], args[i], stands));
            reveal(agrees_network_types);
        }
    }
}

/// One value more.
proof fn lemma_more(
    w: World,
    at: Scope,
    before: Seq<Val>,
    after: Seq<Val>,
    given: Seq<Val>,
    vs: Seq<Value>,
    n: nat,
)
    requires
        1 <= n < given.len(),
        args_worth(w, given, at, vs),
        args_worth(w, before, at, networks_of(given.map_values(|x: Val| text_of(x)), vs, n)),
        after.len() >= before.len(),
        after.take(before.len() as int) == before,
        ({
            let more = match text_of(given[n as int]) {
                Some(text) => blocks_of(own_address(text)),
                None => seq![vs[n as int]],
            };
            &&& after.len() == before.len() + more.len()
            &&& forall|k: int|
                before.len() <= k < after.len() ==> plainly((#[trigger] after[k]).term.formal())
                    && stays_worth(w, after[k].term, at, more[k - before.len()])
        }),
    ensures
        args_worth(
            w,
            after,
            at,
            networks_of(given.map_values(|x: Val| text_of(x)), vs, (n + 1) as nat),
        ),
{
    let first = networks_of(given.map_values(|x: Val| text_of(x)), vs, n);
    let all = networks_of(given.map_values(|x: Val| text_of(x)), vs, (n + 1) as nat);
    assert forall|k: int| 0 <= k < after.len() implies plainly((#[trigger] after[k]).term.formal())
        && stays_worth(w, after[k].term, at, all[k]) by {
        if k < before.len() {
            assert(before[k] == after[k]);
            assert(all[k] == first[k]);
        }
    }
}

} // verus!

/// The block of IPv6 addresses that an IPv4 block maps to: `10.0.0.0/8` is
/// `::ffff:10.0.0.0/104`. The library writes it, which no proof reads.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(block) => block_mapped(own@) == Some(block@),
            None => block_mapped(own@) is None,
        },
)]
fn mapped_block(own: &str) -> Option<String> {
    let (at, bits) = match own.split_once('/') {
        Some((at, bits)) => (at, bits.parse::<u8>().ok()?),
        None => (own, 32),
    };
    let address: std::net::Ipv4Addr = at.parse().ok()?;
    (bits <= 32).then(|| format!("{}/{}", address.to_ipv6_mapped(), 96 + u16::from(bits)))
}

/// The networks that are asked for one that the query writes ([`blocks_of`]).
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@.len() == blocks_of(own@).len(),
        forall|w: World, at: Scope, k: int| #![trigger stays_worth(w, r@[k].term, at, blocks_of(own@)[k])]
            0 <= k < r@.len() ==> plainly(r@[k].term.formal()) && stays_worth(w, r@[k].term, at, blocks_of(own@)[k]),
)]
fn blocks(own: String) -> Vec<Val> {
    proof! { reveal_strlit("0.0.0.0/0"); }
    let mut all = Vec::new();
    if every_ipv4(&own) {
        all.push(constant(Constant::Text("0.0.0.0/0".to_owned()), Ty::Text));
    }
    // An address that a log writes as IPv6 is the IPv4 one to the engine,
    // which holds it so.
    if let Some(mapped) = mapped_block(&own) {
        all.push(constant(Constant::Text(mapped), Ty::Text));
    }
    all.push(constant(Constant::Text(own), Ty::Text));
    all
}

#[verus_verify]
impl Lower<'_> {
    /// `CIDR_MATCH`. An IPv4 address is the IPv6 one it maps to, and a null
    /// network leaves the answer unknown. `None` for a network that only the engine
    /// reads, `fe80::1%eth0`, which [`Lower::reads_networks`] has told.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            asks_networks("cidr_match"@, args@.len()),
            !meaning::computes_network(args@),
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) && (forall|i: int| 0 <= i < args@.len() ==> !written_only(#[trigger] args@[i])) ==> (r matches Some(v) ==> gives_scalars(
                *old(self),
                v,
                "cidr_match"@,
                args@,
                stands,
            )),
    )]
    pub(super) fn in_networks(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        let values = self.values(args, stands);
        proof_decl! {
            let ghost all = values@;
            let ghost texts = values@.map_values(|x: Val| text_of(x));
            let ghost ready = all_proved(args@) && forall|i: int| 0 <= i < args@.len() ==> !written_only(#[trigger] args@[i]);
        }
        let mut given = vec![values[0].again()];
        proof! {
            assert forall|w: World, at: Scope, vs: Seq<Value>| #[trigger] args_worth(w, all, at, vs)
                implies args_worth(w, given@, at, networks_of(texts, vs, 1)) by {
                assert(stays_worth(w, all[0].term, at, vs[0]));
            }
        }
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= values@.len(),
                values@.len() == args@.len(),
                values@ == all,
                asks_networks("cidr_match"@, args@.len()),
                !meaning::computes_network(args@),
                keeps(*old(self), *self),
                ready ==> gives_each(*old(self), all, args@, stands),
                ready ==> forall|k: int| 0 <= k < args@.len() ==> !written_only(#[trigger] args@[k]),
                ready == (all_proved(args@) && forall|i: int| 0 <= i < args@.len() ==> !written_only(#[trigger] args@[i])),
                texts == all.map_values(|x: Val| text_of(x)),
                forall|w: World, at: Scope, vs: Seq<Value>| #[trigger] args_worth(w, all, at, vs)
                    ==> args_worth(w, given@, at, networks_of(texts, vs, i as nat)),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            let block = &values[i];
            if matches!(block.ty, Ty::Null) {
                self.leave_all_out(args);
                let r = constant(Constant::Missing, Ty::Null);
                proof! {
                    if ready { lemma_network_null(*old(self), r, args@, all, i as int, stands); }
                }
                return Some(r);
            }
            proof_decl! {
                let ghost before = given@;
                let ghost mut added: Seq<Val> = Seq::empty();
                let ghost mut written: Option<Text> = None;
            }
            match block.text() {
                Some(text) => {
                    let own = as_own(text);
                    if !addressed(&own) {
                        return None;
                    }
                    proof! { written = Some(own@); }
                    let mut more = blocks(own);
                    proof! { added = more@; }
                    given.append(&mut more);
                }
                None => {
                    let same = block.again();
                    proof! { added = seq![same]; }
                    given.push(same);
                }
            }
            proof! {
                assert(given@ =~= before + added);
                assert(given@.take(before.len() as int) =~= before);
                assert forall|w: World, at: Scope, vs: Seq<Value>| #[trigger] args_worth(w, all, at, vs)
                    implies args_worth(w, given@, at, networks_of(texts, vs, (i + 1) as nat)) by {
                    assert(stays_worth(w, all[i as int].term, at, vs[i as int]));
                    let more = match text_of(all[i as int]) {
                        Some(text) => blocks_of(own_address(text)),
                        None => seq![vs[i as int]],
                    };
                    assert(match written {
                        Some(own) => more == blocks_of(own),
                        None => more == seq![vs[i as int]],
                    });
                    assert forall|k: int| before.len() <= k < given@.len() implies plainly((#[trigger] given@[k]).term.formal())
                        && stays_worth(w, given@[k].term, at, more[k - before.len()]) by {
                        let j = k - before.len();
                        assert(given@[k] == added[j]);
                        assert(stays_worth(w, added[j].term, at, more[j]));
                    }
                    lemma_more(w, at, before, given@, all, vs, i as nat);
                }
            }
            i += 1;
        }
        let row = rows().row("function", "cidr_match")?;
        let term = row_holding(row, &given)?;
        let r = Val {
            term,
            ty: Ty::Bool,
            one: true,
        };
        proof! {
            reveal_strlit("function");
            if ready { lemma_networks(*old(self), r, args@, all, given@, stands); }
        }
        Some(r)
    }

    /// Whether the query writes each network, and a module reads it. Of one that is computed no
    /// module knows the addresses of IPv6 that it has for its addresses of IPv4. It is told
    /// before the arguments are lowered, as [`Lower::writes_enough`] is.
    #[verus_spec(r =>
        requires
            args@.len() > 0,
        ensures
            r ==> !meaning::computes_network(args@),
    )]
    pub(super) fn reads_networks(&self, args: &[Expr]) -> bool {
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= args@.len(),
                forall|k: int| 1 <= k < i ==> !meaning::computed_network(#[trigger] args@[k]),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            let read = match &args[i].says {
                Says::Text(Some(text)) => addressed(&as_own(text.as_str())),
                Says::Text(None) | Says::Null => true,
                Says::List(items) => items.len() != 1,
                _ => false,
            };
            if !read {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Leaves arguments out of the answer, which is null whatever they say.
    #[verus_spec(
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn leave_all_out(&mut self, args: &[Expr]) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                keeps(*old(self), *self),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            self.s
                .leave_out(args[i].outer, "the answer is null whatever it says");
            i += 1;
        }
    }
}
