//! Following the next-page links a platform answers (Sentinel's `nextLink`,
//! Graph's `@odata.nextLink`).
//!
//! A next-page link is the server's URL, and the request that follows it
//! carries the tenant's bearer token. [`NextLinks`] follows a link only to
//! the origin (scheme, host and port) of the first page, so a link to another
//! host never receives the token; it refuses a link it has already followed,
//! so a link that points back never loops; and it stops after
//! [`MAX_PAGES`] pages with an error, never an endless listing.
//!
//! The other pagers (MISP's searches, Carbon Black's results, Datadog's
//! Logs Search, `opentide extract`'s Elastic import) are drivers around the
//! same steps: a page budget fixed before the first request ([`Pages`]),
//! the ids already held ([`Seen`], [`Unique`]) and the rows still wanted
//! ([`Rows`]). [`Census`] is what ends the listings deploy looks a rule up in
//! by its marker, on the six platforms that report a total.
//!
//! Proved with Verus (#2659, `.agents/skills/verus/SKILL.md`): a link
//! [`Followed::follow`] takes is on the first page's origin (as the URLs
//! compare them) and was never followed, and is recorded; a refused one
//! changes nothing; the pages never pass the bound fixed with the first. A
//! [`Pages`] budget grants at most its limit, a [`Seen`] set admits an id
//! once, a [`Unique`] list holds every item offered with a new id, once
//! and in order, and a [`Rows`] listing never underflows its count and
//! reads at most as many pages as the rows it wants, whatever the server
//! answers. A [`Census`] calls a listing whole only when its items, each id
//! once, reach the largest total a page gave (`cargo xtask verify`).
//! Reading a link as a URL and its origin is `url`'s, at the edge. A
//! normal build erases the specs and proofs.

use url::Url;
use vstd::hash_set::HashSetWithView;
use vstd::prelude::*;

/// Why [`Followed::follow`] refuses a link: the kernel's [`LinkError`],
/// past reading the link as a URL.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The link leaves the first page's origin.
    OtherOrigin,
    /// The link was followed before.
    Repeated,
    /// The listing took its pages.
    TooManyPages,
}

/// The links of one listing so far: the pages taken, at most a bound fixed
/// with the first page, and every link followed, the first page's included.
#[verus_verify]
pub struct Followed {
    seen: HashSetWithView<String>,
    pages: usize,
    limit: usize,
}

#[verus_verify]
impl Followed {
    /// A listing whose first page is `first`, of at most `limit` pages (one
    /// when 0).
    #[verus_spec(r =>
        ensures
            r.wf(),
            r.seen() == Set::<Seq<char>>::empty().insert(first@),
            r.pages() == 1,
            r.limit() == if limit == 0 {
                1
            } else {
                limit as nat
            },
    )]
    pub fn new(first: String, limit: usize) -> Self {
        proof! {
            reveal(vstd::laws_eq::obeys_view_eq);
        }
        let mut seen = HashSetWithView::new();
        seen.insert(first);
        Self {
            seen,
            pages: 1,
            limit: if limit == 0 { 1 } else { limit },
        }
    }

    /// The pages taken.
    #[verus_spec(r => ensures r == self.pages())]
    pub fn pages_taken(&self) -> usize {
        self.pages
    }

    /// Takes the page at `next` when it is on the first page's origin
    /// (`same_origin`), was never followed, and the listing has a page
    /// left: the page counted and the link recorded. Else nothing changes,
    /// and the refusal says why, in that order.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).limit() == old(self).limit(),
            final(self).pages() <= final(self).limit(),
            r is Ok ==> same_origin && !old(self).seen().contains(next@) && final(self).seen()
                == old(self).seen().insert(next@) && final(self).pages() == old(self).pages() + 1,
            r is Err ==> final(self).seen() == old(self).seen() && final(self).pages() == old(
                self,
            ).pages(),
            (r == Err::<(), Refusal>(Refusal::OtherOrigin)) == !same_origin,
            (r == Err::<(), Refusal>(Refusal::Repeated)) == (same_origin && old(self).seen().contains(
                next@,
            )),
            (r == Err::<(), Refusal>(Refusal::TooManyPages)) == (same_origin && !old(
                self,
            ).seen().contains(next@) && old(self).pages() >= old(self).limit()),
    )]
    pub fn follow(&mut self, same_origin: bool, next: String) -> Result<(), Refusal> {
        if !same_origin {
            return Err(Refusal::OtherOrigin);
        }
        if self.seen.contains(&next) {
            return Err(Refusal::Repeated);
        }
        if self.pages >= self.limit {
            return Err(Refusal::TooManyPages);
        }
        self.seen.insert(next);
        self.pages += 1;
        Ok(())
    }
}

/// A listing's page budget, fixed before its first request: at most
/// `limit` pages are taken, whatever the server answers.
#[verus_verify]
pub struct Pages {
    taken: usize,
    limit: usize,
}

#[verus_verify]
impl Pages {
    /// No page taken yet, of at most `limit`.
    #[verus_spec(r => ensures r.taken() == 0, r.limit() == limit)]
    pub fn new(limit: usize) -> Self {
        Self { taken: 0, limit }
    }

    /// Takes the next page when one is left: whether it was.
    #[verus_spec(r =>
        ensures
            r == (old(self).taken() < old(self).limit()),
            r ==> final(self).taken() == old(self).taken() + 1,
            !r ==> final(self).taken() == old(self).taken(),
            final(self).limit() == old(self).limit(),
            final(self).taken() <= final(self).limit(),
    )]
    pub fn take(&mut self) -> bool {
        proof! {
            use_type_invariant(&*self);
        }
        if self.taken < self.limit {
            self.taken += 1;
            true
        } else {
            false
        }
    }

    /// The number of the page taken last (1 for the first).
    #[verus_spec(r => ensures r == self.taken())]
    pub fn page(&self) -> usize {
        self.taken
    }
}

/// The ids a listing already held.
#[verus_verify]
pub struct Seen {
    ids: HashSetWithView<String>,
}

#[verus_verify]
impl Seen {
    /// No id yet.
    #[verus_spec(r => ensures r.ids() == Set::<Seq<char>>::empty())]
    pub fn new() -> Self {
        proof! {
            reveal(vstd::laws_eq::obeys_view_eq);
        }
        Self {
            ids: HashSetWithView::new(),
        }
    }

    /// Whether `id` is new, and the ids with it held from now on: an id is
    /// new once.
    #[verus_spec(r =>
        ensures
            r.1 == !self.ids().contains(id@),
            r.0.ids() == self.ids().insert(id@),
    )]
    pub fn first_time(self, id: String) -> (Self, bool) {
        proof! {
            use_type_invariant(&self);
        }
        let mut ids = self.ids;
        let fresh = ids.insert(id);
        (Seen { ids }, fresh)
    }
}

/// Items held once each by their id, in the order first offered: what a
/// listing that a server may repeat collects.
#[verus_verify]
pub struct Unique<T> {
    seen: Seen,
    items: Vec<T>,
    /// The id of each item, in order.
    #[cfg(verus_keep_ghost_body)]
    ids: Ghost<Seq<Seq<char>>>,
}

#[verus_verify]
impl<T> Unique<T> {
    /// No item yet.
    #[verus_spec(r => ensures r.items() == Seq::<T>::empty(), r.ids() == Seq::<Seq<char>>::empty())]
    pub fn new() -> Self {
        proof! {
            Seq::<Seq<char>>::empty().to_set_ensures();
            assert(Seq::<Seq<char>>::empty().to_set() =~= Set::<Seq<char>>::empty());
        }
        proof_with! { ids: Ghost(Seq::empty()) }
        Self {
            seen: Seen::new(),
            items: Vec::new(),
        }
    }

    /// `item`, whose id is `id`, held at the end when no item held has
    /// that id, else dropped: whether it was held.
    #[verus_spec(r =>
        ensures
            r.1 == !self.ids().contains(id@),
            r.1 ==> r.0.items() == self.items().push(item) && r.0.ids() == self.ids().push(id@),
            !r.1 ==> r.0.items() == self.items() && r.0.ids() == self.ids(),
            r.0.ids().no_duplicates(),
            r.0.items().len() == r.0.ids().len(),
    )]
    pub fn keep(self, id: String, item: T) -> (Self, bool) {
        proof! {
            use_type_invariant(&self);
        }
        proof_decl! { let ghost before = self.ids@; }
        let seen = self.seen;
        let mut items = self.items;
        proof! {
            before.to_set_ensures();
        }
        let (seen, fresh) = seen.first_time(id);
        if fresh {
            items.push(item);
        }
        proof_decl! {
            let ghost after = if fresh {
                before.push(id@)
            } else {
                before
            };
        }
        proof! {
            after.to_set_ensures();
            if fresh {
                assert forall|a: Seq<char>| after.contains(a) <==> (before.contains(a) || a
                    == id@) by {
                    if after.contains(a) {
                        let i = choose|i: int| 0 <= i < after.len() && after[i] == a;
                        if i < before.len() {
                            assert(before[i] == a);
                        }
                    }
                    if before.contains(a) {
                        let i = choose|i: int| 0 <= i < before.len() && before[i] == a;
                        assert(after[i] == a);
                    }
                    if a == id@ {
                        assert(after[before.len() as int] == a);
                    }
                }
                assert(after.to_set() =~= before.to_set().insert(id@));
                assert forall|i: int, j: int|
                    0 <= i < after.len() && 0 <= j < after.len() && i != j implies after[i]
                    != after[j] by {
                    if i < before.len() && j < before.len() {
                    } else if i == before.len() {
                        assert(before.contains(before[j]));
                    } else {
                        assert(before.contains(before[i]));
                    }
                }
            } else {
                assert(before.to_set().insert(id@) =~= before.to_set());
            }
        }
        proof_with! { ids: Ghost(after) }
        let r = Unique { seen, items };
        (r, fresh)
    }

    /// The items held, each once by its id, in the order first offered.
    #[verus_spec(r => ensures r@ == self.items())]
    pub fn into_items(self) -> Vec<T> {
        self.items
    }
}

/// What a paged listing counted: whether it read every item the tenant
/// holds. The one count behind every listing deploy reads "no rule carries
/// this marker" from (deployment-state, "Page caps and the end of a
/// listing"): a listing that calls itself whole with a rule missing is a rule
/// created twice.
///
/// An item is counted once by its id, however often a page repeats it, and
/// the listing is whole only when the count reaches the largest total any
/// page gave. Counting the rows instead, or trusting the last page's total,
/// is wrong as soon as the tenant changes between two pages: a rule deleted
/// there moves the ones after it up by one, so one is on no page read, while
/// the rows still add up to the total that fell with it.
///
/// Proved: [`Census::whole`] answers exactly that count
/// (`Census::counted`). From it, `lemma_whole_holds_every_item`: when every
/// item has an id and each was on the tenant while the largest total held, a
/// whole listing holds every item of it. That covers a tenant nobody
/// changes, one that only loses rules while it is listed and one that only
/// gains them. `lemma_a_swap_hides_an_item` is the case no count can tell: a
/// rule deleted and another created between two pages.
#[verus_verify]
pub struct Census {
    seen: Seen,
    /// The items held, each id once and each item without an id on its own.
    count: u64,
    /// The largest total a page gave, 0 before one did.
    largest: u64,
    /// The items that named no id.
    #[cfg(verus_keep_ghost_body)]
    unnamed: Ghost<nat>,
}

#[verus_verify]
impl Census {
    /// Nothing read yet, and no total given.
    #[verus_spec(r =>
        ensures
            r.ids() == Set::<Seq<char>>::empty(),
            r.unnamed() == 0,
            r.largest() == 0,
    )]
    pub fn new() -> Self {
        proof_with! { unnamed: Ghost(0) }
        Self {
            seen: Seen::new(),
            count: 0,
            largest: 0,
        }
    }

    /// Counts an item by its `id` (one that names none counts on its own):
    /// whether it is new to the listing.
    #[verus_spec(r =>
        ensures
            r.0.largest() == self.largest(),
            id matches Some(id) ==> {
                &&& r.1 == !self.ids().contains(id@)
                &&& r.0.ids() == self.ids().insert(id@)
                &&& r.0.unnamed() == self.unnamed()
            },
            id is None ==> r.1 && r.0.ids() == self.ids() && r.0.unnamed() == self.unnamed() + 1,
    )]
    pub fn item(self, id: Option<String>) -> (Self, bool) {
        proof! {
            use_type_invariant(&self);
        }
        proof_decl! {
            let ghost before = self.seen.ids();
            let ghost unnamed = self.unnamed@ + if id is None { 1nat } else { 0nat };
        }
        let (seen, fresh) = match id {
            Some(id) => self.seen.first_time(id),
            None => (self.seen, true),
        };
        // Saturating: 2^64 items are more than any run reads, and a count
        // that stopped short only ever refuses the listing.
        let count = if fresh {
            self.count.saturating_add(1)
        } else {
            self.count
        };
        proof! {
            if id is Some && !fresh {
                assert(before.insert(id->Some_0@) =~= before);
            }
        }
        proof_with! { unnamed: Ghost(unnamed) }
        let r = Self {
            seen,
            count,
            largest: self.largest,
        };
        (r, fresh)
    }

    /// A page's `total`: the listing is measured against the largest.
    #[verus_spec(r =>
        ensures
            r.ids() == self.ids(),
            r.unnamed() == self.unnamed(),
            r.largest() >= self.largest(),
            r.largest() >= total,
            r.largest() == self.largest() || r.largest() == total,
    )]
    pub fn total(self, total: u64) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        proof_decl! { let ghost unnamed = self.unnamed@; }
        proof_with! { unnamed: Ghost(unnamed) }
        Self {
            seen: self.seen,
            count: self.count,
            largest: self.largest.max(total),
        }
    }

    /// Whether the items held reach the largest total a page gave.
    #[verus_spec(r =>
        ensures
            r ==> self.counted(),
            self.ids().len() + self.unnamed() <= u64::MAX ==> r == self.counted(),
    )]
    pub fn whole(&self) -> bool {
        proof! {
            use_type_invariant(self);
        }
        self.count >= self.largest
    }

    /// The items held, for a message.
    #[verus_spec(r => ensures r <= self.ids().len() + self.unnamed())]
    pub fn held(&self) -> usize {
        proof! {
            use_type_invariant(self);
        }
        clamped(self.count)
    }

    /// The largest total a page gave, for a message.
    #[verus_spec(r => ensures r <= self.largest())]
    pub fn expected(&self) -> usize {
        clamped(self.largest)
    }
}

/// `count` as a `usize`: the most one holds when it does not fit.
#[verus_spec(r => ensures r as nat == count as nat || (r == usize::MAX && r < count))]
#[expect(
    clippy::cast_possible_truncation,
    clippy::checked_conversions,
    reason = "the proof reads the comparison: a count that does not fit is the most a usize holds"
)]
fn clamped(count: u64) -> usize {
    if count <= usize::MAX as u64 {
        count as usize
    } else {
        usize::MAX
    }
}

/// How many more rows a listing that wants `wanted` asks for when it holds
/// `held`: never below zero.
#[verus_spec(r =>
    ensures
        r == if held < wanted {
            wanted - held
        } else {
            0
        },
)]
pub fn rows_left(wanted: usize, held: usize) -> usize {
    wanted.saturating_sub(held)
}

#[verus_verify]
impl Rows {
    /// The rows still wanted: what the next page asks for.
    #[verus_spec(r => ensures r == self.wanted() - self.held())]
    pub fn left(&self) -> usize {
        proof! {
            use_type_invariant(self);
        }
        rows_left(self.wanted, self.held)
    }
}

/// A listing that wants `wanted` rows, read a page at a time (Carbon
/// Black's results, Datadog's Logs Search): the rows held, and whether it
/// reads on. It reads another page only after
/// one that brought rows while fewer than `wanted` are held, so it reads at
/// most `wanted` pages (one when `wanted` is 0), whatever the server
/// answers.
#[verus_verify]
pub struct Rows {
    wanted: usize,
    held: usize,
    done: bool,
    /// The pages it said to read after the first.
    #[cfg(verus_keep_ghost_body)]
    reads: Ghost<nat>,
}

#[verus_verify]
impl Rows {
    /// No page read yet, of a listing that wants `wanted` rows.
    #[verus_spec(r =>
        ensures
            r.wanted() == wanted,
            r.held() == 0,
            r.reads() == 0,
            !r.done(),
    )]
    pub fn new(wanted: usize) -> Self {
        proof_with! { reads: Ghost(0) }
        Self {
            wanted,
            held: 0,
            done: false,
        }
    }

    /// A page read that offers `offered` rows, whether the server named
    /// another (`next`), and whether the page is the one read before it
    /// (`repeated`: a server that ignores the offset asked for answers its
    /// first page again): how many of its rows to keep, and whether to read
    /// on.
    ///
    /// A repeated page, or one read after the listing stopped, keeps no row
    /// and stops it; any other keeps what is still wanted of it. The listing
    /// reads on only when it has not stopped, the page is not a repeat,
    /// kept rows, and fewer than `wanted` are held with them; else it stops.
    /// At most `wanted` pages are read in all (`reads() + 1`, where
    /// `reads()` is 0 or below `wanted`).
    #[verus_spec(r =>
        ensures
            r.0 == if old(self).done() || repeated {
                0
            } else if offered < old(self).wanted() - old(self).held() {
                offered as int
            } else {
                old(self).wanted() - old(self).held()
            },
            final(self).held() == old(self).held() + r.0,
            final(self).held() <= final(self).wanted(),
            r.1 == (!old(self).done() && !repeated && next && r.0 > 0 && final(self).held()
                < final(self).wanted()),
            final(self).wanted() == old(self).wanted(),
            r.1 ==> final(self).reads() == old(self).reads() + 1,
            !r.1 ==> final(self).reads() == old(self).reads() && final(self).done(),
            final(self).reads() == 0 || final(self).reads() < final(self).wanted(),
    )]
    pub fn page(&mut self, offered: usize, next: bool, repeated: bool) -> (usize, bool) {
        proof! {
            use_type_invariant(&*self);
        }
        let left = self.wanted - self.held;
        let kept = if self.done || repeated {
            0
        } else if offered < left {
            offered
        } else {
            left
        };
        let held = self.held + kept;
        let more = !self.done && !repeated && next && kept > 0 && held < self.wanted;
        proof_decl! {
            let ghost reads = if more {
                self.reads@ + 1
            } else {
                self.reads@
            };
        }
        // One assignment: the counts move together.
        proof_with! { reads: Ghost(reads) }
        let call_1 = Self {
            wanted: self.wanted,
            held,
            done: !more,
        };
        *self = call_1;
        proof! {
            use_type_invariant(&*self);
        }
        (kept, more)
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl Followed {
    /// The links followed, the first page's included.
    pub closed spec fn seen(self) -> Set<Seq<char>> {
        self.seen@
    }

    /// The pages taken, the first included.
    pub closed spec fn pages(self) -> nat {
        self.pages as nat
    }

    /// The most pages the listing takes, fixed with its first.
    pub closed spec fn limit(self) -> nat {
        self.limit as nat
    }

    /// At least the first page, at most `limit`, and a usable set: what
    /// `new` makes and every `follow` keeps (the step mutates the set in
    /// place, which a type invariant would refuse).
    pub closed spec fn wf(self) -> bool {
        &&& 1 <= self.pages <= self.limit
        &&& self.seen.well_formed()
    }
}

impl Pages {
    /// The pages taken.
    pub closed spec fn taken(self) -> nat {
        self.taken as nat
    }

    /// The most pages taken.
    pub closed spec fn limit(self) -> nat {
        self.limit as nat
    }

    /// Never more than the limit.
    #[verifier::type_invariant]
    spec fn within(self) -> bool {
        self.taken <= self.limit
    }
}

impl Seen {
    /// The ids held.
    pub closed spec fn ids(self) -> Set<Seq<char>> {
        self.ids@
    }

    /// The set is usable.
    #[verifier::type_invariant]
    spec fn usable(self) -> bool {
        self.ids.well_formed()
    }
}

impl<T> Unique<T> {
    /// The items held.
    pub closed spec fn items(self) -> Seq<T> {
        self.items@
    }

    /// The id of each item held, in order: no two the same.
    pub closed spec fn ids(self) -> Seq<Seq<char>> {
        self.ids@
    }

    /// One id per item, none twice, and the set of them is what `seen`
    /// holds.
    #[verifier::type_invariant]
    spec fn once_each(self) -> bool {
        &&& self.items@.len() == self.ids@.len()
        &&& self.ids@.no_duplicates()
        &&& self.seen.ids() == self.ids@.to_set()
    }
}

impl Census {
    /// The ids held.
    pub closed spec fn ids(self) -> Set<Seq<char>> {
        self.seen.ids()
    }

    /// The items held that name no id.
    pub closed spec fn unnamed(self) -> nat {
        self.unnamed@
    }

    /// The largest total a page gave.
    pub closed spec fn largest(self) -> nat {
        self.largest as nat
    }

    /// Whether the items held, each id once, reach the largest total.
    pub open spec fn counted(self) -> bool {
        self.ids().len() + self.unnamed() >= self.largest()
    }

    /// The count is the items held, or stopped at the most a `u64` holds.
    #[verifier::type_invariant]
    spec fn counts(self) -> bool {
        &&& self.count as nat <= self.seen.ids().len() + self.unnamed@
        &&& self.count < u64::MAX ==> self.count as nat == self.seen.ids().len() + self.unnamed@
        &&& self.count == u64::MAX ==> self.seen.ids().len() + self.unnamed@ >= u64::MAX
    }
}

/// What a whole listing means: when every item read has an id, each was among
/// the items `tenant` held, and a page gave a total no smaller than their
/// number, the listing holds every one of them. No rule is missing.
///
/// `tenant` is what the tenant held when the largest total was given: all of
/// it for a tenant nobody changes; its first state for one that only loses
/// rules while it is listed (later pages show a part of it); its last for one
/// that only gains them.
pub proof fn lemma_whole_holds_every_item(census: Census, tenant: Set<Seq<char>>)
    requires
        census.counted(),
        census.unnamed() == 0,
        census.ids().subset_of(tenant),
        census.largest() >= tenant.len(),
    ensures
        census.ids() == tenant,
{
    vstd::set_lib::lemma_len_subset(census.ids(), tenant);
    vstd::set_lib::lemma_subset_equality(census.ids(), tenant);
}

/// The limit of any count: the pages of a tenant that loses the item `gone`
/// and gains `new` between two of them can hold as many items as every total
/// says and still miss `hidden`, which was there throughout. No reader of
/// totals can tell, so nothing here claims it.
pub proof fn lemma_a_swap_hides_an_item(gone: Seq<char>, new: Seq<char>, hidden: Seq<char>)
    requires
        gone != new,
        gone != hidden,
        new != hidden,
    ensures
        ({
            let first = Set::<Seq<char>>::empty().insert(gone).insert(hidden);
            let last = Set::<Seq<char>>::empty().insert(hidden).insert(new);
            let read = Set::<Seq<char>>::empty().insert(gone).insert(new);
            read.len() == first.len() && read.len() == last.len() && first.contains(hidden)
                && last.contains(hidden) && !read.contains(hidden)
        }),
{
}

impl Rows {
    /// The rows wanted.
    pub closed spec fn wanted(self) -> nat {
        self.wanted as nat
    }

    /// The rows held, at most the rows wanted.
    pub closed spec fn held(self) -> nat {
        self.held as nat
    }

    /// The pages it said to read after the first: the listing reads
    /// `reads() + 1` pages.
    pub closed spec fn reads(self) -> nat {
        self.reads@
    }

    /// Whether it stopped.
    pub closed spec fn done(self) -> bool {
        self.done
    }

    /// Each page read after the first followed a page that brought rows,
    /// and was read while fewer than `wanted` rows were held: `reads <= held
    /// <= wanted`, and `reads < wanted`.
    #[verifier::type_invariant]
    spec fn within(self) -> bool {
        &&& self.reads@ <= self.held
        &&& self.held <= self.wanted
        &&& (self.reads@ == 0 || self.reads@ < self.wanted)
    }
}

} // verus!

impl Default for Seen {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Default for Unique<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for Followed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Followed")
            .field("pages", &self.pages)
            .field("limit", &self.limit)
            .finish_non_exhaustive()
    }
}

impl std::fmt::Debug for Pages {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Pages")
            .field("taken", &self.taken)
            .field("limit", &self.limit)
            .finish()
    }
}

impl Default for Census {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for Census {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Census")
            .field("held", &self.count)
            .field("expected", &self.largest)
            .finish_non_exhaustive()
    }
}

impl std::fmt::Debug for Rows {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Rows")
            .field("wanted", &self.wanted)
            .field("held", &self.held)
            .finish_non_exhaustive()
    }
}

impl std::fmt::Debug for Seen {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Seen").finish_non_exhaustive()
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for Unique<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Unique")
            .field("items", &self.items)
            .finish_non_exhaustive()
    }
}

/// How many pages a listing may take: far more than any workspace's rules
/// (ARM and Graph answer 100 or more a page).
pub const MAX_PAGES: usize = 1000;

/// Why a next-page link is not followed.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum LinkError {
    /// The link is not a URL.
    #[error("the next-page link is not a URL")]
    NotAUrl,
    /// The link leaves the first page's origin: the token is not sent there.
    #[error(
        "the next-page link points to {link}, not to {first}, where the listing started; it is \
         not followed, so the tenant's token is not sent there"
    )]
    OtherOrigin {
        /// `scheme://host[:port]` of the first page.
        first: String,
        /// `scheme://host[:port]` of the link.
        link: String,
    },
    /// The link was followed before: the listing would loop.
    #[error("the next-page link repeats one already followed; the listing would never end")]
    Repeated,
    /// The listing took [`MAX_PAGES`] pages and still has another.
    #[error("the listing still has a next page after {0} pages; it is stopped there")]
    TooManyPages(usize),
}

/// The pages of one listing, from its first page's URL.
///
/// Its `Debug` shows each URL without its query, userinfo and fragment: a
/// next-page link carries a cursor, and a first page may carry a key (#2847).
pub struct NextLinks {
    first: Url,
    current: Url,
    /// The pages taken and the links followed ([`Followed`], proved).
    followed: Followed,
}

impl std::fmt::Debug for NextLinks {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NextLinks")
            .field("first", &crate::transport::url_shown(&self.first))
            .field("current", &crate::transport::url_shown(&self.current))
            .field("followed", &self.followed)
            .finish()
    }
}

impl NextLinks {
    /// A listing whose first page is `first`.
    ///
    /// # Errors
    ///
    /// `first` is not a URL.
    pub fn new(first: &str) -> Result<Self, LinkError> {
        Self::with_limit(first, MAX_PAGES)
    }

    /// [`NextLinks::new`], stopping after `limit` pages.
    ///
    /// # Errors
    ///
    /// `first` is not a URL.
    pub fn with_limit(first: &str, limit: usize) -> Result<Self, LinkError> {
        let first = Url::parse(first).map_err(|_| LinkError::NotAUrl)?;
        Ok(Self {
            current: first.clone(),
            followed: Followed::new(first.as_str().to_owned(), limit),
            first,
        })
    }

    /// The URL of the page after the current one, from the server's `link`
    /// (absolute, or relative to the current page).
    ///
    /// # Errors
    ///
    /// The link is not a URL, leaves the first page's origin, was followed
    /// before, or the listing already took its pages.
    pub fn follow(&mut self, link: &str) -> Result<String, LinkError> {
        let next = self.current.join(link).map_err(|_| LinkError::NotAUrl)?;
        let same_origin = next.origin() == self.first.origin();
        match self.followed.follow(same_origin, next.as_str().to_owned()) {
            Ok(()) => {
                self.current = next;
                Ok(self.current.as_str().to_owned())
            }
            Err(Refusal::OtherOrigin) => Err(LinkError::OtherOrigin {
                first: crate::error::origin(&self.first),
                link: crate::error::origin(&next),
            }),
            Err(Refusal::Repeated) => Err(LinkError::Repeated),
            Err(Refusal::TooManyPages) => Err(LinkError::TooManyPages(self.followed.pages_taken())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Debug` shows each pager's counters, not an empty string.
    #[test]
    fn the_pagers_print_their_counters() {
        assert_eq!(
            format!("{:?}", Followed::new(FIRST.to_owned(), 3)),
            "Followed { pages: 1, limit: 3, .. }"
        );
        assert_eq!(
            format!("{:?}", Pages::new(4)),
            "Pages { taken: 0, limit: 4 }"
        );
        assert_eq!(
            format!("{:?}", Rows::new(7)),
            "Rows { wanted: 7, held: 0, .. }"
        );
        assert_eq!(format!("{:?}", Seen::new()), "Seen { .. }");
        assert_eq!(
            format!("{:?}", Unique::<u8>::new()),
            "Unique { items: [], .. }"
        );
        let (census, _) = Census::new().total(5).item(None);
        assert_eq!(format!("{census:?}"), "Census { held: 1, expected: 5, .. }");
    }

    const FIRST: &str = "https://management.azure.com/rules?api-version=1";

    #[test]
    fn a_link_on_the_same_origin_is_followed() {
        let mut links = NextLinks::new(FIRST).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(
            links.follow("https://management.azure.com/rules?api-version=1&$skipToken=2"),
            Ok("https://management.azure.com/rules?api-version=1&$skipToken=2".to_owned())
        );
        assert_eq!(
            links.follow("/rules?api-version=1&$skipToken=3"),
            Ok("https://management.azure.com/rules?api-version=1&$skipToken=3".to_owned()),
            "a relative link is the current page's"
        );
    }

    #[test]
    fn a_link_to_another_origin_is_refused() {
        for link in [
            "https://evil.example/loop",
            "http://management.azure.com/rules",
            "https://management.azure.com:8443/rules",
            "https://management.azure.com.evil.example/rules",
            "//evil.example/rules",
        ] {
            let mut links = NextLinks::new(FIRST).unwrap_or_else(|error| panic!("{error}"));
            assert!(
                matches!(links.follow(link), Err(LinkError::OtherOrigin { .. })),
                "{link}"
            );
        }
        let mut links = NextLinks::new(FIRST).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(
            links
                .follow("https://evil.example/loop")
                .map_err(|e| e.to_string()),
            Err("the next-page link points to https://evil.example, not to \
                 https://management.azure.com, where the listing started; it is not followed, \
                 so the tenant's token is not sent there"
                .to_owned())
        );
    }

    #[test]
    fn a_repeated_link_is_refused() {
        let mut links = NextLinks::new(FIRST).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(links.follow(FIRST), Err(LinkError::Repeated), "itself");
        let mut links = NextLinks::new(FIRST).unwrap_or_else(|error| panic!("{error}"));
        let second = "https://management.azure.com/rules?page=2";
        assert!(links.follow(second).is_ok());
        assert!(
            links
                .follow("https://management.azure.com/rules?page=3")
                .is_ok()
        );
        assert_eq!(links.follow(second), Err(LinkError::Repeated), "a cycle");
    }

    #[test]
    fn the_pages_are_capped() {
        let mut links = NextLinks::with_limit(FIRST, 3).unwrap_or_else(|error| panic!("{error}"));
        assert!(links.follow("/rules?page=2").is_ok());
        assert!(links.follow("/rules?page=3").is_ok());
        assert_eq!(
            links.follow("/rules?page=4"),
            Err(LinkError::TooManyPages(3))
        );
    }

    /// The drivers' steps, as the pagers use them.
    #[test]
    fn the_steps_bound_the_pages_and_hold_each_id_once() {
        let mut pages = Pages::new(2);
        assert!(pages.take() && pages.page() == 1);
        assert!(pages.take() && pages.page() == 2);
        assert!(!pages.take() && pages.page() == 2);
        let mut kept = Unique::new();
        for (id, item) in [("a", 1), ("b", 2), ("a", 3)] {
            (kept, _) = kept.keep(id.to_owned(), item);
        }
        assert_eq!(kept.into_items(), [1, 2]);
        let (seen, first) = Seen::new().first_time("x".to_owned());
        assert!(first);
        assert!(!seen.first_time("x".to_owned()).1);
        assert_eq!(rows_left(5, 7), 0);
        assert_eq!(rows_left(5, 2), 3);
        let mut rows = Rows::new(5);
        assert_eq!(rows.left(), 5);
        assert_eq!(rows.page(2, true, false), (2, true));
        assert_eq!(rows.page(1, true, false), (1, true));
        assert_eq!(rows.left(), 2);
        assert_eq!(
            rows.page(0, true, false),
            (0, false),
            "a page that brought no row"
        );
        assert_eq!(
            rows.page(1, true, false),
            (0, false),
            "a listing that stopped stays stopped"
        );
        let mut rows = Rows::new(5);
        assert_eq!(rows.page(9, true, false), (5, false), "every row wanted");
        assert_eq!(rows.left(), 0);
        assert_eq!(
            Rows::new(5).page(2, false, false),
            (2, false),
            "no next page"
        );
        assert_eq!(
            Rows::new(0).page(1, true, false),
            (0, false),
            "no row wanted"
        );
        let mut rows = Rows::new(5);
        assert_eq!(rows.page(2, true, false), (2, true));
        assert_eq!(rows.page(2, true, true), (0, false), "a repeated page");
        assert_eq!(rows.left(), 3);
    }

    /// A server that answers one row a page and always names another is
    /// read at most `wanted` pages.
    #[test]
    fn a_listing_reads_at_most_its_wanted_rows_pages() {
        let mut rows = Rows::new(4);
        let mut pages = 1;
        while rows.page(1, true, false).1 {
            pages += 1;
        }
        assert_eq!(pages, 4);
    }

    #[test]
    fn a_first_page_that_is_not_a_url_is_refused() {
        assert!(matches!(NextLinks::new("rules"), Err(LinkError::NotAUrl)));
    }
}
