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
//! ([`rows_left`], [`reads_more`]).
//!
//! Proved with Verus (#2659, `.agents/skills/verus/SKILL.md`): a link
//! [`Followed::follow`] takes is on the first page's origin (as the URLs
//! compare them) and was never followed, and is recorded; a refused one
//! changes nothing; the pages never pass the bound fixed with the first. A
//! [`Pages`] budget grants at most its limit, a [`Seen`] set admits an id
//! once, a [`Unique`] list holds every item offered with a new id, once
//! and in order, and the row counts never underflow, and stop a listing
//! within its rows whatever the server answers (`cargo xtask verify`).
//! Reading a link as a URL and its origin is `url`'s, at the edge. A
//! normal build erases the specs and proofs.

use url::Url;
use vstd::hash_set::HashSetWithView;
use vstd::prelude::*;

verus! {

/// Why [`Followed::follow`] refuses a link: the kernel's [`LinkError`],
/// past reading the link as a URL.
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
pub struct Followed {
    seen: HashSetWithView<String>,
    pages: usize,
    limit: usize,
}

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

    /// At least the first page, at most `limit`.
    #[verifier::type_invariant]
    spec fn bounded(self) -> bool {
        &&& 1 <= self.pages <= self.limit
        &&& self.seen.well_formed()
    }

    /// A listing whose first page is `first`, of at most `limit` pages (one
    /// when 0).
    pub fn new(first: String, limit: usize) -> (r: Self)
        ensures
            r.seen() == Set::<Seq<char>>::empty().insert(first@),
            r.pages() == 1,
            r.limit() == if limit == 0 {
                1
            } else {
                limit as nat
            },
    {
        proof {
            reveal(vstd::laws_eq::obeys_view_eq);
        }
        let mut seen = HashSetWithView::new();
        seen.insert(first);
        Self { seen, pages: 1, limit: if limit == 0 { 1 } else { limit } }
    }

    /// A listing of one page with no link recorded: what
    /// [`NextLinks`] holds while it steps.
    pub fn stand_in() -> (r: Self)
        ensures
            r.seen() == Set::<Seq<char>>::empty(),
            r.pages() == 1,
            r.limit() == 1,
    {
        proof {
            reveal(vstd::laws_eq::obeys_view_eq);
        }
        Self { seen: HashSetWithView::new(), pages: 1, limit: 1 }
    }

    /// The pages taken.
    pub fn pages_taken(&self) -> (r: usize)
        ensures
            r == self.pages(),
    {
        self.pages
    }

    /// Takes the page at `next` when it is on the first page's origin
    /// (`same_origin`), was never followed, and the listing has a page
    /// left: the page counted and the link recorded. Else nothing changes,
    /// and the refusal says why, in that order.
    pub fn follow(self, same_origin: bool, next: String) -> (r: (Self, Result<(), Refusal>))
        ensures
            r.0.limit() == self.limit(),
            r.0.pages() <= r.0.limit(),
            r.1 is Ok ==> same_origin && !self.seen().contains(next@) && r.0.seen()
                == self.seen().insert(next@) && r.0.pages() == self.pages() + 1,
            r.1 is Err ==> r.0.seen() == self.seen() && r.0.pages() == self.pages(),
            (r.1 == Err::<(), Refusal>(Refusal::OtherOrigin)) == !same_origin,
            (r.1 == Err::<(), Refusal>(Refusal::Repeated)) == (same_origin
                && self.seen().contains(next@)),
            (r.1 == Err::<(), Refusal>(Refusal::TooManyPages)) == (same_origin
                && !self.seen().contains(next@) && self.pages() >= self.limit()),
    {
        proof {
            use_type_invariant(&self);
        }
        if !same_origin {
            return (self, Err(Refusal::OtherOrigin));
        }
        if self.seen.contains(&next) {
            return (self, Err(Refusal::Repeated));
        }
        if self.pages >= self.limit {
            return (self, Err(Refusal::TooManyPages));
        }
        let pages = self.pages;
        let limit = self.limit;
        let mut seen = self.seen;
        seen.insert(next);
        (Followed { seen, pages: pages + 1, limit }, Ok(()))
    }
}

/// A listing's page budget, fixed before its first request: at most
/// `limit` pages are taken, whatever the server answers.
pub struct Pages {
    taken: usize,
    limit: usize,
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

    /// No page taken yet, of at most `limit`.
    pub fn new(limit: usize) -> (r: Self)
        ensures
            r.taken() == 0,
            r.limit() == limit,
    {
        Self { taken: 0, limit }
    }

    /// Takes the next page when one is left: whether it was.
    pub fn take(&mut self) -> (r: bool)
        ensures
            r == (old(self).taken() < old(self).limit()),
            r ==> final(self).taken() == old(self).taken() + 1,
            !r ==> final(self).taken() == old(self).taken(),
            final(self).limit() == old(self).limit(),
            final(self).taken() <= final(self).limit(),
    {
        proof {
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
    pub fn page(&self) -> (r: usize)
        ensures
            r == self.taken(),
    {
        self.taken
    }
}

/// The ids a listing already held.
pub struct Seen {
    ids: HashSetWithView<String>,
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

    /// No id yet.
    pub fn new() -> (r: Self)
        ensures
            r.ids() == Set::<Seq<char>>::empty(),
    {
        proof {
            reveal(vstd::laws_eq::obeys_view_eq);
        }
        Self { ids: HashSetWithView::new() }
    }

    /// Whether `id` is new, and the ids with it held from now on: an id is
    /// new once.
    pub fn first_time(self, id: String) -> (r: (Self, bool))
        ensures
            r.1 == !self.ids().contains(id@),
            r.0.ids() == self.ids().insert(id@),
    {
        proof {
            use_type_invariant(&self);
        }
        let mut ids = self.ids;
        let fresh = ids.insert(id);
        (Seen { ids }, fresh)
    }
}

/// Items held once each by their id, in the order first offered: what a
/// listing that a server may repeat collects.
pub struct Unique<T> {
    seen: Seen,
    items: Vec<T>,
    /// The id of each item, in order.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "ghost: the proofs read it, a normal build erases them")
    )]
    ids: Ghost<Seq<Seq<char>>>,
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

    /// No item yet.
    pub fn new() -> (r: Self)
        ensures
            r.items() == Seq::<T>::empty(),
            r.ids() == Seq::<Seq<char>>::empty(),
    {
        proof {
            Seq::<Seq<char>>::empty().to_set_ensures();
            assert(Seq::<Seq<char>>::empty().to_set() =~= Set::<Seq<char>>::empty());
        }
        Self { seen: Seen::new(), items: Vec::new(), ids: Ghost(Seq::empty()) }
    }

    /// `item`, whose id is `id`, held at the end when no item held has
    /// that id, else dropped: whether it was held.
    pub fn keep(self, id: String, item: T) -> (r: (Self, bool))
        ensures
            r.1 == !self.ids().contains(id@),
            r.1 ==> r.0.items() == self.items().push(item) && r.0.ids() == self.ids().push(id@),
            !r.1 ==> r.0.items() == self.items() && r.0.ids() == self.ids(),
            r.0.ids().no_duplicates(),
            r.0.items().len() == r.0.ids().len(),
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost before = self.ids@;
        let seen = self.seen;
        let mut items = self.items;
        proof {
            before.to_set_ensures();
        }
        let (seen, fresh) = seen.first_time(id);
        if fresh {
            items.push(item);
        }
        let ghost after = if fresh {
            before.push(id@)
        } else {
            before
        };
        proof {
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
        let r = Unique { seen, items, ids: Ghost(after) };
        (r, fresh)
    }

    /// The items held, each once by its id, in the order first offered.
    pub fn into_items(self) -> (r: Vec<T>)
        ensures
            r@ == self.items(),
    {
        self.items
    }
}

/// How many more rows a listing that wants `wanted` asks for when it holds
/// `held`: never below zero.
pub fn rows_left(wanted: usize, held: usize) -> (r: usize)
    ensures
        r == if held < wanted {
            wanted - held
        } else {
            0
        },
{
    wanted.saturating_sub(held)
}

/// Whether a listing reads another page after one that took it from
/// `before` rows to `after`: only when the page brought rows, the listing
/// still wants more than it holds, and the server named a next page. So a
/// listing reads at most `wanted` pages, whatever the server answers.
pub fn reads_more(wanted: usize, before: usize, after: usize, next: bool) -> (r: bool)
    ensures
        r ==> before < after < wanted,
        r == (next && before < after && after < wanted),
{
    next && before < after && after < wanted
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
#[derive(Debug)]
pub struct NextLinks {
    first: Url,
    current: Url,
    /// The pages taken and the links followed ([`Followed`], proved).
    followed: Followed,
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
        let followed = std::mem::replace(&mut self.followed, Followed::stand_in());
        let (followed, step) = followed.follow(same_origin, next.as_str().to_owned());
        self.followed = followed;
        match step {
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
        assert!(reads_more(5, 2, 3, true));
        assert!(!reads_more(5, 3, 3, true), "a page that brought no row");
        assert!(!reads_more(5, 3, 5, true), "every row wanted");
        assert!(!reads_more(5, 2, 3, false), "no next page");
    }

    #[test]
    fn a_first_page_that_is_not_a_url_is_refused() {
        assert!(matches!(NextLinks::new("rules"), Err(LinkError::NotAUrl)));
    }
}
