---
title: Proofs
description: What the workspace proves with Verus, how it runs, and the trusted base every proof rests on.
---

# Proofs

The workspace proves parts of its foundation with [Verus](https://github.com/verus-lang/verus):
for every input, not the inputs a test tried. The epic is
[#2587](https://github.com/opentidehq/opentide/issues/2587); how a proof is scoped, written and
reviewed is the [`verus`](../../.agents/skills/verus/SKILL.md) skill. This page lists what is
proved and what each proof takes on trust.

## Running it

| What | Where |
|------|-------|
| The Verus release, its SHA-256, the Rust release it runs on, the `vstd` it published, the crates it proves | [`xtask/verus.toml`](../../xtask/verus.toml), the one place that names them |
| Install it (the release's prebuilt zip, as Verus's `INSTALL.md` describes) | `export PATH="$(scripts/verus-install.sh):$PATH"` ([`scripts/verus-install.sh`](../../scripts/verus-install.sh)) |
| Prove every listed crate | `cargo xtask verify` (`-p <crate>` for one; `--check` checks the pin alone) |
| CI | the `verify` job of `ci.yml`, under `PR gate`, when a verified crate, a workspace crate below one, the pin or the command changes, and on every push ([`.github/AGENTS.md`](../../.github/AGENTS.md)) |

`cargo xtask verify` first checks that the pin and the workspace agree: the root `Cargo.toml`
pins the `vstd` of that release exactly, `Cargo.lock` holds it and its `verus_builtin*`, and the
crates the pin lists are exactly the ones with `[package.metadata.verus] verify = true`. Then it
runs `cargo verus verify` on each, in the target directory's `verus/`: Verus compiles with its own
Rust release, whose artefacts a normal build cannot use.

A normal build (`cargo build`, the wheel, the WebAssembly targets) erases every `spec` and `proof`
function, contract and ghost statement: what ships is the plain Rust. It still compiles `vstd` and
the `verus!` macro (`verus_builtin_macros`, `verus_syn`), all MIT or MIT/Apache-2.0.

**Upgrading Verus** is a change of its own: a release whose `vstd` is on crates.io (the release
that published it, not a later commit: Verus refuses a `vstd` of another commit), its SHA-256 and
Rust release in the pin, the `vstd` line in the root `Cargo.toml`, `Cargo.lock`, then every proof
re-run and whatever the new `vstd` renamed fixed.

## What is proved

| Crate | Module | Contract |
|-------|--------|----------|
| `opentide-parse` | `token_set` | A `TokenKind` is below `CAPACITY` (a type invariant; `TokenKind::new` is `None` for any other kind); `TokenSet`'s view is the kinds whose bit is set; `of` is the set of a list exactly when every kind fits, and `with`, `union`, `contains` and `is_empty` are insert, union, membership and emptiness of that view. None of them can panic ([#2588](https://github.com/opentidehq/opentide/issues/2588)) |
| `opentide-connectors` | `deadline` | On nanoseconds as `u128`: `sum_nanos` and `times_nanos` are the sum and product capped at the longest `Duration` (`Duration::saturating_add`, `saturating_mul`), and `horizon_nanos`, a deadline's distance from now, is the timeout capped at 30 years; none can overflow or panic, for every input, `Duration::MAX` included, and each is monotone (`lemma_monotone`). Every deadline and sum of a user's timeout goes through them: the transport's deadline and read timeout, CrowdStrike's and SentinelOne's search waits, `opentide serve`'s client transport ([#2663](https://github.com/opentidehq/opentide/issues/2663)) |
| `opentide-connectors` | `retry` | `wait_nanos` gives a wait exactly when `may_resend` allows it (a request that never left, one refused for a rate limit, or an idempotent request answered 408, 429, 502, 503 or 504) and fewer than `max_retries` resends were made; `backoff_nanos` is `base * 2^retry` capped at `MAX_BACKOFF`, with no overflow for any base and retry; every `Retry-After` honoured (`honour`) is at most `MAX_BACKOFF`. `Resends`, which `HttpClient::send` and `RetryPolicy::wait_out` count their attempts with, holds at most `max_retries` resends, each after an attempt `may_resend` allows (a type invariant): at most `max_retries + 1` sends, and a `POST` or `PATCH` the tenant answered, a 502 included, is sent once ([#2629](https://github.com/opentidehq/opentide/issues/2629)). The HTTP stack, the async loops that call `Resends` once per attempt, reading the `Retry-After` text and the method's idempotency table are outside the model |
| `opentide-connectors` | `pace`, and the rate limits' waits | `Rate::decide`, the decision `Pacer::reserve` makes on a key's calls with the lock held, is the reference `step` (drop the calls a window old or more, grant when fewer than `limit` remain); on a monotone clock every run of calls on a key grants at most `limit` in any window of `window` (`theorem_paced`, over every sequence of call times); a refusal's wait is positive and at most the window, and the same call after it is granted when no other was in between (so `Pacer::wait` never spins). Every `Retry-After` a tenant sends is capped as documented: Google SecOps' header and `RetryInfo.retryDelay` at `MAX_BACKOFF` (`retry::honour`), Bitdefender's at 120 s else 60 s (`retry::wait_nanos` on a rate limit), Datadog's `X-RateLimit-Reset` waited only up to 120 s and three times (`datadog::rate_limited`) ([#2622](https://github.com/opentidehq/opentide/issues/2622)). The async wait, the clock and reading the headers are outside the model |
| `opentide-connectors` | `paging` | `Followed::follow`, the step `NextLinks::follow` takes, records a link only when it is on the first page's origin (as `url` compares them) and was never followed, counts its page, and never passes the bound fixed with the first page; a refusal changes nothing and says why in a fixed order. A `Pages` budget, fixed before the first request, grants at most its limit (MISP's two searches, `opentide extract`'s Elastic import); `Seen` admits an id once (MISP's events, Elastic's rules), `Unique` holds every item offered with a new id once and in order (MISP's clusters); `rows_left` never underflows and `reads_more` reads on only after a page that brought rows while fewer than `wanted` are held, so Carbon Black's and Datadog's pagers read at most `wanted` pages whatever the server answers ([#2659](https://github.com/opentidehq/opentide/issues/2659)). Parsing a link and its origin (`url`), and the async loops that call the steps, are outside the model |
| `opentide-spec` | the crate | Ghost specs the other proofs share: UTF-8 and UTF-16 lengths of a `Seq<char>` (additive over concatenation, monotonic over prefixes, one to four bytes and one or two units a char), splices and their undo, sorted disjoint spans from their neighbours |

## The trusted base

A proof shows the code meets its contract **given** what is listed here. Anything not on this list
that a proof relies on is a review finding.

| Trusted | Why | Where |
|---------|-----|-------|
| Verus (`rust_verify`, `verus_builtin_macros`) and the Rust compiler it drives | the verifier itself: it translates the code to the solver's logic, and erases ghost code from the build | the release in `xtask/verus.toml` |
| Z3 4.16.0 | the solver that discharges each obligation | bundled in the release zip |
| `vstd`'s specifications of the standard library, and its proved lemmas | what `u64` shifts, `[T; N]` indexing and `Seq` mean in a proof | the pinned `vstd` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |

| `HashSetWithView<String>` (vstd) | `paging`'s sets of links and ids: vstd's verified wrapper of `std::collections::HashSet`, resting on its specification of `HashSet` and its axiom that `String` obeys the key model (hashing agrees with equality) | `Followed`, `Seen` in `crates/opentide-connectors/src/paging.rs` |
| The `Duration` and `Instant` edge | time is no type Verus reasons about (vstd declares `Duration` opaque): the kernels take nanoseconds, and plain Rust outside `verus!` turns a `Duration` into them (`Duration::as_nanos`, exact) and back (`deadline::duration`: whole seconds and the nanoseconds under one, `Duration::MAX` past it), and adds a horizon of at most 30 years to the clock (`Instant::checked_add`, the clock itself when it would overflow) | `nanos`, `duration`, `deadline_from` in `crates/opentide-connectors/src/deadline.rs`; tested against `Duration`'s own saturating arithmetic |

No `assume`, `admit`, `#[verifier::external_body]` or `assume_specification` is in a merged proof.
A proof that needs one adds its row here, with its reason, in the same pull request.
