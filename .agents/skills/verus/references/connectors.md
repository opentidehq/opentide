# Proving a connector

What is proved is what opentide sends and in what order, never what the vendor does with it.
SentinelOne is the pattern
([#5276](https://github.com/opentidehq/opentide/issues/5276)): read
`crates/opentide-connectors/src/wire.rs`, then `sentinel_one/deploy.rs` from its first line and its
last block.

**Four promises,** the same for each connector:

1. A rule is created only after the whole listing was read and holds none of ours, unless the caller
   asked for a create that names no rule to look for (the SDK's).
2. A rule is updated, disabled or deleted only when it is ours.
3. What is sent is the compiled body, changed only in fields the connector names.
4. An answer that cannot be read is an error, never "not there".

**The parts:**

| Part | What it holds |
|------|---------------|
| `wire.rs` (shared) | `Wire::open(line)` takes a *licence*, a ghost predicate over what was sent and answered so far and the next call. `Wire::send` requires it. This is all that is trusted of the network. Never write a second model beside it |
| `deploy/steps.rs` (shared) | which request comes next, and what it rests on (`Grounds`). The connector's loop drives `Step`; it decides nothing itself |
| `<platform>/read.rs` | one `spec fn` for each thing an answer can say, and the function that equals it. Say when it is refused too (`r is None <==> ..`), or promise 4 is not proved |
| `deploy/listed.rs` (shared) | the run's listing (`Held`) as a type whose invariant is what it was read from: every page, then each change the tenant confirmed (`Made`, `Gone`). `list` follows the pages and counts the rules. `deploy/kept.rs` lets `Listings` keep it |
| `deploy/members.rs` (shared) | a member of a JSON answer, an id as text |
| `<platform>/listed.rs` | what the vendor's answers mean, and nothing else: `Address` (where the rules are), `Paging` (the call of a page and how one reads), `Place` (which answer creates a rule, which show that one is gone). A listing that is one answer implements `Place` without `Paging` |
| `<platform>/deploy.rs` | the licences (`may_send`, `may_retire`), the calls, the loop. Texts and bookkeeping go in small `external_body` functions with no `ensures`. A licence says what may be sent; the `ensures` says what is then reported (`reported`). Write both |

**The order that worked:** `read.rs`; the licence, as a page someone can read without the code; the
listing; the calls; the loop. Then break the code on purpose, once for each promise, and see the proof
refuse it.

- **Evidence travels in types.** `happened(exchange)` comes from an answer alone. Code the proof does
  not read (a cache, a lock) can carry a value whose invariant says what happened; it cannot make one.
  Its constructor has a `requires`, which nothing checks in unproved code: name its callers in
  `tests/wire.rs`. Nor does Verus check a function without an attribute in the same file, which can
  still reach the private fields: trait `impl`s of such a type go in the parent module. `cargo xtask
  verify-scope` names the ones that break an invariant.
- **Have it attacked before you call it done.** Sixteen breaks were refused and the contracts still
  had holes: a reader looking for wrong code that verifies found that a failed read could be reported
  as a delete, and that a new rule could be listed without its marker. Ask of each result, "what if
  this line answered something else?", and not only of what is sent.
- **Check at run time what a proof cannot know.** The cache may hand back a listing of another scope:
  the deploy compares, and fails the lookup.
- **A page says what comes after it** (`Next`): `At` a cursor, `End`, or `Counted` when only the total
  tells. Rules the total counts and deploy never looks for (the vendor's own) go in `others`.
- **"Read after" is a `Stamp`.** Take `wire.now()` after an answer; `held.since(stamp)` says that the
  listing began later. An unconfirmed create is settled by such a listing alone.
- **A connector with a client of its own** (rate limits, resends) implements `Carrier` for it, and has
  its own test that the request on the network is the call.
- **An existential in a licence needs its witness.** Carry it in a ghost value (`Seen`, `Grounds`)
  from where it was found to the `send`, and give the predicate a name to trigger on.
- **In an `async fn`,** a contract's own `spec fn` takes `&self`, a loop's invariant repeats the
  wire's licence, and `if let .. && ..` chains are refused.
- **`a matches P(x) && b matches Q(y) ==> c`** reads as `a matches P(x) && (b matches Q(y) ==> c)`.
  Write `a matches P(x) ==> (b matches Q(y) ==> c)`.
- **Open a page's definitions once, in a lemma for one more page** (`#[verifier::opaque]` on the
  recursive ones): a paging loop that opens them itself runs out of budget.
- **The run's listing is `Listings`** (`deploy/listing.rs`, proved). A platform gives it a `ListedRule`:
  `key` (how ids compare: `Exact`, or a `Naming` of its own) and `marks` (what the lookup reads, which a
  copy keeps). `Vec` of it is a listing. After a delete call `forget`, after a not-found answer nothing
  confirmed call `doubt`.
- **State behind a lock is a plain value with a ghost log.** Prove each step on the value and trust the
  lock for one thing, that steps come one after the other (`listing/lock.rs`). An `async fn` takes no
  ghost argument: pass what the caller knows in a small struct (`Seen`).
- **"Some earlier state said so" is a weak promise.** `ensures` that only says a listing was true once
  also holds of a stale one. Say in which turn it was served, and which load answered it.
- **A closure that returns a borrowing `async fn`'s future** stops this Verus ("ill-typed AIR code").
  Put that call alone in an `external_body` function with the callee's contract.
- **The tests that hold the trusted part** are `src/wire_tests.rs` (the request on the network is the
  call) and `tests/wire.rs`: add the connector to its `PROVED` list.

**What it cost.** For SentinelOne, 980 lines of code took 1,560 lines of contracts and proof, and the
310 of the shared parts took 330. It found two bugs
([#5309](https://github.com/opentidehq/opentide/issues/5309),
[#5310](https://github.com/opentidehq/opentide/issues/5310)).
