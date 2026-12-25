//! Verus: proved in #5318
//!
//! What a listing is made of: a rule told by its id ([`ListedRule`]), under
//! the platform's own reading of ids ([`Naming`]), and the rules of a tenant
//! ([`Listed`]), which a rule the run created joins and one it deleted leaves
//! while every other keeps its place. A normal build erases the specs and
//! proofs.

use std::sync::Arc;

use vstd::prelude::*;

/// Ids are compared as they are written.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct Exact;

verus! {

/// How a platform compares ids.
pub trait Naming {
    /// What two spellings of one id share, and no two ids do.
    spec fn name(id: Seq<char>) -> Seq<char>;
}

impl Naming for Exact {
    open spec fn name(id: Seq<char>) -> Seq<char> {
        id
    }
}

/// Which rule a value is.
pub trait Keyed {
    /// The name of its id; `None` for a rule listed without one.
    spec fn key(&self) -> Option<Seq<char>>;

    /// What a lookup by marker reads of it: a copy keeps it.
    spec fn marks(&self) -> Seq<Seq<char>>;
}

/// The text of an id.
pub trait Text {
    spec fn text(&self) -> Seq<char>;
}

/// What a listing is, to the proof.
pub trait Rules: Sized {
    /// A rule of it.
    type Rule: ListedRule;

    /// A rule the run created, with what shows that it did.
    type Made: ListedRule<Ids = <Self::Rule as ListedRule>::Ids>;

    /// A rule the run deleted, with what shows that it is gone.
    type Gone: Named;

    /// Which rules it holds, in order.
    spec fn keys(&self) -> Seq<Option<Seq<char>>>;

    /// Whether it is a listing of the place `made` is in.
    spec fn takes(&self, made: Self::Made) -> bool;

    /// Whether it is a listing of the place `gone` was in.
    spec fn drops(&self, gone: Self::Gone) -> bool;
}

impl Text for String {
    open spec fn text(&self) -> Seq<char> {
        self@
    }
}

impl<R: ListedRule> Rules for Vec<R> {
    type Rule = R;

    type Made = R;

    type Gone = String;

    open spec fn keys(&self) -> Seq<Option<Seq<char>>> {
        keys_of(self@)
    }

    open spec fn takes(&self, made: R) -> bool {
        true
    }

    open spec fn drops(&self, gone: String) -> bool {
        true
    }
}

impl<L: Rules, W> Rules for Result<L, W> {
    type Rule = L::Rule;

    type Made = L::Made;

    type Gone = L::Gone;

    open spec fn keys(&self) -> Seq<Option<Seq<char>>> {
        match self {
            Ok(listing) => listing.keys(),
            Err(_) => Seq::empty(),
        }
    }

    open spec fn takes(&self, made: L::Made) -> bool {
        self is Ok && self->Ok_0.takes(made)
    }

    open spec fn drops(&self, gone: L::Gone) -> bool {
        self is Ok && self->Ok_0.drops(gone)
    }
}

/// Which rules `rules` are.
pub open spec fn keys_of<R: Keyed>(rules: Seq<R>) -> Seq<Option<Seq<char>>> {
    rules.map_values(|rule: R| rule.key())
}

/// `keys` but `name`, in order.
pub open spec fn without(keys: Seq<Option<Seq<char>>>, name: Seq<char>) -> Seq<Option<Seq<char>>>
    decreases keys.len(),
{
    if keys.len() == 0 {
        keys
    } else if keys.last() == Some(name) {
        without(keys.drop_last(), name)
    } else {
        without(keys.drop_last(), name).push(keys.last())
    }
}

/// Whether `a` and `b` are listings of one place.
pub open spec fn alike<T: Rules>(a: T, b: T) -> bool {
    &&& forall|made: T::Made| #[trigger] a.takes(made) == b.takes(made)
    &&& forall|gone: T::Gone| #[trigger] a.drops(gone) == b.drops(gone)
}

/// The name of `id` on the platform `T` lists.
pub open spec fn name_of<T: Rules>(id: Seq<char>) -> Seq<char> {
    <<T::Rule as ListedRule>::Ids as Naming>::name(id)
}

/// Whether `listing` holds the rule `name`.
pub open spec fn listed<T: Rules>(listing: T, name: Seq<char>) -> bool {
    listing.keys().contains(Some(name))
}

/// The texts of `all`.
pub open spec fn texts_of(all: Seq<String>) -> Seq<Seq<char>> {
    all.map_values(|text: String| text@)
}

/// Taking a rule out leaves every other.
pub proof fn lemma_without(keys: Seq<Option<Seq<char>>>, name: Seq<char>)
    ensures
        forall|key: Option<Seq<char>>| #[trigger]
            without(keys, name).contains(key) <==> keys.contains(key) && key != Some(name),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let before = keys.drop_last();
        lemma_without(before, name);
        assert(keys =~= before.push(keys.last()));
        assert forall|key: Option<Seq<char>>| #[trigger]
            without(keys, name).contains(key) <==> keys.contains(key) && key != Some(name) by {
            lemma_pushed(before, keys.last(), key);
            lemma_pushed(without(before, name), keys.last(), key);
            assert(without(before, name).contains(key) <==> before.contains(key) && key != Some(
                name,
            ));
        }
    }
}

/// One more item.
pub proof fn lemma_pushed<X>(items: Seq<X>, item: X, x: X)
    ensures
        items.push(item).contains(x) <==> items.contains(x) || x == item,
{
    let all = items.push(item);
    if items.contains(x) {
        let j = choose|j: int| 0 <= j < items.len() && items[j] == x;
        assert(all[j] == x);
    }
    assert(all[items.len() as int] == item);
    if all.contains(x) {
        let j = choose|j: int| 0 <= j < all.len() && all[j] == x;
        if j < items.len() {
            assert(items[j] == x);
        }
    }
}

/// `without` of a sequence, from its first items on.
proof fn lemma_without_step(keys: Seq<Option<Seq<char>>>, name: Seq<char>, i: int)
    requires
        0 <= i < keys.len(),
    ensures
        without(keys.take(i + 1), name) == if keys[i] == Some(name) {
            without(keys.take(i), name)
        } else {
            without(keys.take(i), name).push(keys[i])
        },
{
    assert(keys.take(i + 1).drop_last() =~= keys.take(i));
}

} // verus!

/// A rule of a listing, told by its id on the tenant.
#[verus_verify]
pub trait ListedRule: Keyed + Sized + Send + Sync + 'static {
    /// How the platform compares ids.
    type Ids: Naming;

    /// Whether this is the rule *id*.
    #[verus_spec(r => ensures r == (self.key() == Some(<Self::Ids as Naming>::name(id@))))]
    fn is(&self, id: &str) -> bool;

    /// The same rule.
    #[verus_spec(r => ensures r.key() == self.key(), r.marks() == self.marks())]
    fn again(&self) -> Self;
}

/// What names a rule.
#[verus_verify]
pub trait Named: Text + Send + 'static {
    /// Its id.
    #[verus_spec(r => ensures r@ == self.text())]
    fn id(&self) -> &str;
}

#[verus_verify]
impl Named for String {
    #[verus_spec]
    fn id(&self) -> &str {
        self.as_str()
    }
}

/// What a run keeps of a tenant's rules.
#[verus_verify]
pub trait Listed: Rules + Send + Sync + 'static {
    /// The rules, in the order the tenant listed them.
    #[verus_spec(r => ensures keys_of(r@) == self.keys())]
    fn rules(&self) -> &[Self::Rule];

    /// *made* is on the tenant under *id*: it takes the place of the rule held
    /// under that id, if any, and every other keeps its own.
    #[verus_spec(
        requires
            made.key() == Some(name_of::<Self>(id@)),
        ensures
            final(self).keys() == if old(self).takes(*made) {
                without(old(self).keys(), name_of::<Self>(id@)).push(made.key())
            } else {
                old(self).keys()
            },
            alike(*old(self), *final(self)),
    )]
    fn add(&mut self, id: &str, made: &Self::Made);

    /// *gone* is not on the tenant any more: every other rule keeps its place.
    #[verus_spec(
        ensures
            final(self).keys() == if old(self).drops(*gone) {
                without(old(self).keys(), name_of::<Self>(gone.text()))
            } else {
                old(self).keys()
            },
            alike(*old(self), *final(self)),
    )]
    fn remove(&mut self, gone: &Self::Gone);

    /// The same listing.
    #[verus_spec(r => ensures r.keys() == self.keys(), alike(*self, r))]
    fn again(&self) -> Self;
}

/// The same *texts*.
#[verus_spec(r => ensures texts_of(r@) == texts_of(texts@))]
pub fn copied(texts: &[String]) -> Vec<String> {
    let mut all: Vec<String> = Vec::with_capacity(texts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            texts_of(all@) == texts_of(texts@).take(i as int),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        proof_decl! { let ghost before = all@; }
        all.push(texts[i].as_str().to_owned());
        proof! {
            assert(texts_of(all@) =~= texts_of(before).push(texts@[i as int]@));
            assert(texts_of(all@) =~= texts_of(texts@).take(i + 1));
        }
        i += 1;
    }
    proof! { assert(texts_of(texts@).take(i as int) =~= texts_of(texts@)); }
    all
}

/// Takes the rules *id* out of *rules*.
#[verus_spec(
    ensures
        keys_of(final(rules)@) == without(keys_of(old(rules)@), <R::Ids as Naming>::name(id@)),
        kept_from(old(rules)@, final(rules)@, <R::Ids as Naming>::name(id@)),
)]
fn take_out<R: ListedRule>(rules: &mut Vec<R>, id: &str) {
    proof_decl! {
        let ghost all = rules@;
        let ghost name = <R::Ids as Naming>::name(id@);
        let ghost mut n: int = 0;
    }
    let mut i = 0;
    proof! {
        assert(rules@.take(0) =~= all.take(0).filter(|rule: R| rule.key() != Some(name)));
        assert(rules@ =~= rules@.take(0) + all.skip(0));
        assert(keys_of(all).take(0) =~= Seq::empty());
        assert(keys_of(rules@.take(0)) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rules@.len(),
            0 <= n <= all.len(),
            name == <R::Ids as Naming>::name(id@),
            rules@.skip(i as int) == all.skip(n),
            rules@.take(i as int) == all.take(n).filter(|rule: R| rule.key() != Some(name)),
            keys_of(rules@.take(i as int)) == without(keys_of(all).take(n), name),
        decreases rules@.len() - i,
    ))]
    while i < rules.len() {
        proof_decl! { let ghost before = rules@; }
        proof! {
            assert(rules@.skip(i as int).len() > 0);
            assert(n < all.len());
            assert(rules@[i as int] == rules@.skip(i as int)[0]);
            assert(all.skip(n)[0] == all[n]);
            assert(all.take(n + 1).drop_last() =~= all.take(n));
            reveal(Seq::filter);
            lemma_without_step(keys_of(all), name, n);
        }
        if rules[i].is(id) {
            rules.remove(i);
            proof! { assert(rules@.take(i as int) =~= before.take(i as int)); }
        } else {
            i += 1;
            proof! {
                assert(rules@.take(i as int) =~= before.take(i - 1).push(before[i - 1]));
                assert(keys_of(rules@.take(i as int)) =~= keys_of(before.take(i - 1)).push(before[i - 1].key()));
            }
        }
        proof! {
            n = n + 1;
            assert(rules@.skip(i as int) =~= before.skip(before.len() - rules@.len() + i));
            assert(all.skip(n) =~= all.skip(n - 1).skip(1));
            assert(rules@.skip(i as int) =~= all.skip(n));
        }
    }
    proof! {
        assert(rules@.skip(i as int).len() == 0);
        assert(rules@.take(i as int) =~= rules@);
        assert(all.take(n) =~= all);
        assert(keys_of(all).take(n) =~= keys_of(all));
    }
}

verus! {

/// Whether `after` is `before` but the rules `name`: the very same, in order.
pub closed spec fn kept_from<R: ListedRule>(
    before: Seq<R>,
    after: Seq<R>,
    name: Seq<char>,
) -> bool {
    after == before.filter(|rule: R| rule.key() != Some(name))
}

} // verus!
#[verus_verify]
impl<R: ListedRule> Listed for Vec<R> {
    #[verus_spec]
    fn rules(&self) -> &[R] {
        self.as_slice()
    }

    #[verus_spec(ensures exists|made_again: R| made_again.key() == made.key() && made_again.marks() == made.marks() && kept_from(old(self)@, #[trigger] final(self)@.drop_last(), name_of::<Self>(id@)) && final(self)@.last() == made_again)]
    fn add(&mut self, id: &str, made: &R) {
        take_out(self, id);
        proof_decl! { let ghost before = self@; }
        self.push(made.again());
        proof! {
            assert(self@.drop_last() =~= before);
            assert(keys_of(self@) =~= keys_of(before).push(made.key()));
        }
    }

    #[verus_spec(ensures kept_from(old(self)@, final(self)@, name_of::<Self>(gone@)))]
    fn remove(&mut self, gone: &String) {
        take_out(self, gone.as_str());
    }

    #[verus_spec(r =>
        ensures
            r@.len() == self@.len(),
            forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k]).marks() == self@[k].marks(),
    )]
    fn again(&self) -> Self {
        let mut rules: Vec<R> = Vec::with_capacity(self.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self@.len(),
                keys_of(rules@) == keys_of(self@).take(i as int),
                rules@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] rules@[k]).marks() == self@[k].marks(),
            decreases self@.len() - i,
        ))]
        while i < self.len() {
            proof_decl! { let ghost before = rules@; }
            rules.push(self[i].again());
            proof! {
                assert(keys_of(rules@) =~= keys_of(before).push(self@[i as int].key()));
                assert(keys_of(rules@) =~= keys_of(self@).take(i + 1));
            }
            i += 1;
        }
        proof! { assert(keys_of(self@).take(i as int) =~= keys_of(self@)); }
        rules
    }
}

/// A listing that may be a failure of the connector's own: it holds no rule,
/// and nothing changes it.
#[verus_verify]
impl<L: Listed, W: Clone + Send + Sync + 'static> Listed for Result<L, W> {
    #[verus_spec]
    fn rules(&self) -> &[L::Rule] {
        match self {
            Ok(listing) => listing.rules(),
            Err(_) => {
                proof! { assert(keys_of(Seq::<L::Rule>::empty()) =~= Seq::empty()); }
                &[]
            }
        }
    }

    #[verus_spec]
    fn add(&mut self, id: &str, made: &L::Made) {
        if let Ok(listing) = self {
            listing.add(id, made);
        }
    }

    #[verus_spec]
    fn remove(&mut self, gone: &L::Gone) {
        if let Ok(listing) = self {
            listing.remove(gone);
        }
    }

    #[verus_spec]
    fn again(&self) -> Self {
        match self {
            Ok(listing) => Ok(listing.again()),
            Err(why) => Err(why.clone()),
        }
    }
}

/// *listing*'s own value: itself when nobody else holds it, else the same
/// listing again.
#[verus_spec(r => ensures r.keys() == listing.keys(), alike(*listing, r))]
pub fn owned_value<L: Listed>(listing: Arc<L>) -> L {
    match Arc::try_unwrap(listing) {
        Ok(listing) => listing,
        Err(listing) => listing.as_ref().again(),
    }
}
/// Whether *listing* holds the rule *id*.
#[verus_spec(r => ensures r == listed(*listing, name_of::<T>(id@)))]
pub fn holds<T: Listed>(listing: &T, id: &str) -> bool {
    let rules = listing.rules();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rules@.len(),
            keys_of(rules@) == listing.keys(),
            forall|k: int| 0 <= k < i ==> #[trigger] listing.keys()[k] != Some(name_of::<T>(id@)),
        decreases rules@.len() - i,
    ))]
    while i < rules.len() {
        proof! { assert(keys_of(rules@)[i as int] == rules@[i as int].key()); }
        if rules[i].is(id) {
            return true;
        }
        i += 1;
    }
    false
}
