//! What `[[overrides]]` have in common in `lint.toml` and `backtest.toml`: the
//! `conditions` that say when an entry applies ([`applies`]), the patterns of
//! `paths` ([`match_path`]) and how the layers of a file merge
//! ([`merge_overrides`]). One copy, which both files read.
//!
//! Proved against the definitions of `specs/linting.md` ("The file", "Path
//! patterns" and "Layers"), which RFC 0048, Appendix A, writes out. A text is
//! its characters here, so that `?` is one character and not one byte.

use opentide_core::glob;
use vstd::prelude::*;

/// A text, character by character.
pub type Text = Vec<char>;

/// A text as its characters.
#[must_use]
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
pub fn text(of: &str) -> Text {
    of.chars().collect()
}

/// Whether two texts are the same, letter case included.
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
pub(crate) fn same(a: &[char], b: &[char]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof! { assert(a@ =~= b@); }
    true
}

/// The segments of a path or of a pattern: the texts between its slashes.
#[must_use]
#[verus_spec(r =>
    ensures
        texts(r@) == segments(path@),
)]
pub fn split(path: &[char]) -> Vec<Text> {
    let mut all: Vec<Text> = Vec::new();
    let mut last: Text = Vec::new();
    let mut i: usize = 0;
    proof! {
        assert(last@ =~= path@.take(0));
        assert(texts(all@).push(last@) =~= segments(path@.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= path@.len(),
            texts(all@).push(last@) == segments(path@.take(i as int)),
        decreases path@.len() - i,
    ))]
    while i < path.len() {
        let c = path[i];
        proof_decl! {
            let ghost was = texts(all@);
            let ghost end = last@;
        }
        proof! {
            assert(path@.take(i + 1).drop_last() =~= path@.take(i as int));
            assert(path@.take(i + 1).last() == c);
            assert(was.push(end).drop_last() =~= was);
        }
        if c == '/' {
            all.push(last);
            last = Vec::new();
            proof! {
                assert(texts(all@) =~= was.push(end));
                assert(last@ =~= Seq::<char>::empty());
            }
        } else {
            last.push(c);
        }
        i += 1;
    }
    proof! { assert(path@.take(i as int) =~= path@); }
    proof_decl! { let ghost was = texts(all@); let ghost end = last@; }
    all.push(last);
    proof! { assert(texts(all@) =~= was.push(end)); }
    all
}

/// Whether a segment is `**`, any run of folders.
#[verus_spec(r =>
    ensures
        r == (segment@ == seq!['*', '*']),
)]
fn is_any_run(segment: &[char]) -> bool {
    let r = segment.len() == 2 && segment[0] == '*' && segment[1] == '*';
    proof! {
        if r {
            assert(segment@ =~= seq!['*', '*']);
        }
    }
    r
}

/// Whether the path with these segments matches the pattern with those
/// (`specs/linting.md`, "Path patterns").
#[must_use]
#[verus_spec(r =>
    ensures
        r == path_matches(texts(pattern@), texts(path@)),
)]
pub fn match_path(pattern: &[Text], path: &[Text]) -> bool {
    let n = path.len();
    // The empty pattern matches at the end of the path alone.
    let mut row: Vec<bool> = Vec::with_capacity(n);
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == path@.len(),
            j <= n,
            row@.len() == j,
            forall|k: int| 0 <= k < j ==> !#[trigger] row@[k],
        decreases n - j,
    ))]
    while j < n {
        row.push(false);
        j += 1;
    }
    row.push(true);
    let mut i = pattern.len();
    proof! {
        assert forall|k: int| 0 <= k <= n implies #[trigger] row@[k] == path_matches(
            texts(pattern@).skip(i as int), texts(path@).skip(k)) by {
            assert(texts(pattern@).skip(i as int).len() == 0);
            assert(texts(path@).skip(k).len() == n - k);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == path@.len(),
            i <= pattern@.len(),
            row@.len() == n + 1,
            forall|k: int| 0 <= k <= n ==> #[trigger] row@[k] == path_matches(
                texts(pattern@).skip(i as int), texts(path@).skip(k)),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let part = &pattern[i];
        let star = is_any_run(part);
        let mut fits: Vec<bool> = Vec::with_capacity(n);
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == path@.len(),
                j <= n,
                fits@.len() == j,
                forall|k: int| 0 <= k < j ==> star || #[trigger] fits@[k] == segment_matches(
                    part@, texts(path@)[k]),
            decreases n - j,
        ))]
        while j < n {
            fits.push(!star && glob::matches(part, &path[j], '*', Some('?')));
            j += 1;
        }
        let next = glob::before(star, fits.as_slice(), row.as_slice());
        proof! {
            let p = texts(pattern@).skip(i as int);
            assert(p[0] == part@);
            assert(p.skip(1) =~= texts(pattern@).skip(i + 1));
            lemma_row(p, texts(path@), fits@, row@, next@, 0);
        }
        row = next;
    }
    proof! {
        assert(texts(pattern@).skip(0) =~= texts(pattern@));
        assert(texts(path@).skip(0) =~= texts(path@));
    }
    row[0]
}

/// A key of `conditions`.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key {
    /// `kinds`: `threat`, `objective` or `rule`.
    Kinds,
    /// `paths`: patterns of the object's path.
    Paths,
    /// `objective_priority`.
    ObjectivePriority,
    /// `platforms`: platform ids.
    Platforms,
    /// `tenants`: tenant names.
    Tenants,
    /// `severity`: the block's alert severity.
    Severity,
    /// `status`: the block's own status.
    Status,
    /// `flags`: any one of them on the block.
    Flags,
    /// `uses`: what the block's query does.
    Uses,
}

/// The `conditions` of an entry. `None`: the key is not written. An empty list
/// is refused where the file is read, and matches nothing here.
#[verus_verify]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Conditions {
    /// `kinds`.
    pub kinds: Option<Vec<Text>>,
    /// `paths`.
    pub paths: Option<Vec<Text>>,
    /// `objective_priority`.
    pub objective_priority: Option<Vec<Text>>,
    /// `platforms`.
    pub platforms: Option<Vec<Text>>,
    /// `tenants`.
    pub tenants: Option<Vec<Text>>,
    /// `severity`.
    pub severity: Option<Vec<Text>>,
    /// `status`.
    pub status: Option<Vec<Text>>,
    /// `flags`.
    pub flags: Option<Vec<Text>>,
    /// `uses`.
    pub uses: Option<Vec<Text>>,
}

/// What one platform block has. A key it lacks is an empty list.
#[verus_verify]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Block {
    /// Its platform.
    pub platforms: Vec<Text>,
    /// The tenants it deploys to.
    pub tenants: Vec<Text>,
    /// Its alert severity.
    pub severity: Vec<Text>,
    /// Its own status.
    pub status: Vec<Text>,
    /// Its flags.
    pub flags: Vec<Text>,
    /// What its query does.
    pub uses: Vec<Text>,
}

/// What an object has, and its platform blocks.
#[verus_verify]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Object {
    /// Its kind.
    pub kinds: Vec<Text>,
    /// Its path from the workspace root, with `/` between folders.
    pub paths: Vec<Text>,
    /// The priorities of the objectives it is linked to, or its own.
    pub objective_priority: Vec<Text>,
    /// Its platform blocks.
    pub blocks: Vec<Block>,
}

/// Whether one of the values a key wants is one the object has.
#[verus_spec(r =>
    ensures
        r == meets(k, want@, have@),
)]
fn any_meets(k: Key, want: &[Text], have: &[Text]) -> bool {
    let path = matches!(k, Key::Paths);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            path == (k == Key::Paths),
            i <= want@.len(),
            forall|a: int, b: int| 0 <= a < i && 0 <= b < have@.len() ==> !#[trigger] value_meets(
                k, want@[a]@, have@[b]@),
        decreases want@.len() - i,
    ))]
    while i < want.len() {
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                path == (k == Key::Paths),
                i < want@.len(),
                j <= have@.len(),
                forall|b: int| 0 <= b < j ==> !#[trigger] value_meets(k, want@[i as int]@, have@[b]@),
            decreases have@.len() - j,
        ))]
        while j < have.len() {
            let hit = if path {
                match_path(split(&want[i]).as_slice(), split(&have[j]).as_slice())
            } else {
                same(&want[i], &have[j])
            };
            if hit {
                proof! { assert(value_meets(k, want@[i as int]@, have@[j as int]@)); }
                return true;
            }
            j += 1;
        }
        i += 1;
    }
    false
}

/// Whether a key matches: it is not written, or one of its values matches.
#[verus_spec(r =>
    ensures
        r == (want is Some ==> meets(k, want->0@, have@)),
)]
fn key_meets(k: Key, want: Option<&Vec<Text>>, have: &[Text]) -> bool {
    match want {
        None => true,
        Some(values) => any_meets(k, values.as_slice(), have),
    }
}

/// Whether every key that is written matches the object and its block `b`, or
/// the object alone when it has no such block.
#[verus_spec(r =>
    ensures
        r == block_meets(*want, *o, b as int),
)]
fn meets_block(want: &Conditions, o: &Object, b: usize) -> bool {
    let whole = key_meets(Key::Kinds, want.kinds.as_ref(), &o.kinds)
        && key_meets(Key::Paths, want.paths.as_ref(), &o.paths)
        && key_meets(
            Key::ObjectivePriority,
            want.objective_priority.as_ref(),
            &o.objective_priority,
        );
    let none: Vec<Text> = Vec::new();
    let own = if b < o.blocks.len() {
        let x = &o.blocks[b];
        key_meets(Key::Platforms, want.platforms.as_ref(), &x.platforms)
            && key_meets(Key::Tenants, want.tenants.as_ref(), &x.tenants)
            && key_meets(Key::Severity, want.severity.as_ref(), &x.severity)
            && key_meets(Key::Status, want.status.as_ref(), &x.status)
            && key_meets(Key::Flags, want.flags.as_ref(), &x.flags)
            && key_meets(Key::Uses, want.uses.as_ref(), &x.uses)
    } else {
        key_meets(Key::Platforms, want.platforms.as_ref(), &none)
            && key_meets(Key::Tenants, want.tenants.as_ref(), &none)
            && key_meets(Key::Severity, want.severity.as_ref(), &none)
            && key_meets(Key::Status, want.status.as_ref(), &none)
            && key_meets(Key::Flags, want.flags.as_ref(), &none)
            && key_meets(Key::Uses, want.uses.as_ref(), &none)
    };
    proof! {
        assert(none@ =~= Seq::<Text>::empty());
        lemma_every_key(*want, *o, b as int);
    }
    whole && own
}

/// Whether an entry applies: every key it sets matches, for one block. The
/// block is the finding's own (`Some`), or any of the object's for a finding on
/// the whole object (`None`).
#[must_use]
#[verus_spec(r =>
    requires
        block is Some ==> block->0 < o.blocks@.len(),
    ensures
        r == applying(*want, *o, block),
)]
pub fn applies(want: &Conditions, o: &Object, block: Option<usize>) -> bool {
    if let Some(own) = block {
        let r = meets_block(want, o, own);
        proof! {
            assert(candidate(*o, block, own as int));
        }
        return r;
    }
    if o.blocks.is_empty() {
        let r = meets_block(want, o, 0);
        proof! { assert(candidate(*o, block, 0)); }
        return r;
    }
    let mut b: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            block is None,
            o.blocks@.len() > 0,
            b <= o.blocks@.len(),
            forall|k: int| 0 <= k < b ==> !#[trigger] block_meets(*want, *o, k),
        decreases o.blocks@.len() - b,
    ))]
    while b < o.blocks.len() {
        if meets_block(want, o, b) {
            proof! { assert(candidate(*o, block, b as int)); }
            return true;
        }
        b += 1;
    }
    false
}

/// The place of the last entry with the name of `e`.
#[verus_spec(r =>
    ensures
        r is None ==> !name_in(all@, e.called()) && replaced(e, all@) == e,
        r matches Some(at) ==> at < all@.len() && name_in(all@, e.called()) && replaced(e, all@)
            == all@[at as int],
)]
fn last_named<'a, T: Named>(e: &'a T, all: &[&'a T]) -> Option<usize> {
    let mut i: usize = all.len();
    proof! { assert(all@.take(i as int) =~= all@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            replaced(e, all@) == replaced(e, all@.take(i as int)),
            forall|k: int| i <= k < all@.len() ==> (#[trigger] all@[k]).called() != e.called(),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof! { assert(all@.take(i + 1).drop_last() =~= all@.take(i as int)); }
        if all[i].same_name(e) {
            return Some(i);
        }
    }
    None
}

/// The entries of two layers as one list: an old entry keeps its place, and is
/// replaced whole by the new one of its name. The rest of `new` follows, in its
/// own order.
#[must_use]
#[verus_spec(r =>
    requires
        distinct_names(old@),
        distinct_names(new@),
    ensures
        r@ == merged(old@, new@),
        distinct_names(r@),
)]
pub fn merge_overrides<'a, T: Named>(old: &[&'a T], new: &[&'a T]) -> Vec<&'a T> {
    let mut all: Vec<&'a T> = Vec::with_capacity(old.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= old@.len(),
            all@ == old@.take(i as int).map_values(|e: &'a T| replaced(e, new@)),
        decreases old@.len() - i,
    ))]
    while i < old.len() {
        let e = old[i];
        proof_decl! { let ghost was = all@; }
        match last_named(e, new) {
            Some(at) => all.push(new[at]),
            None => all.push(e),
        }
        proof! {
            assert(old@.take(i + 1) =~= old@.take(i as int).push(e));
            assert(all@ =~= old@.take(i + 1).map_values(|e: &'a T| replaced(e, new@)));
        }
        i += 1;
    }
    proof_decl! { let ghost kept = all@; }
    proof! {
        assert(old@.take(i as int) =~= old@);
        assert(new@.take(0) =~= Seq::empty());
        assert(all@ =~= kept + added(old@, new@.take(0)));
    }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= new@.len(),
            all@ == kept + added(old@, new@.take(j as int)),
        decreases new@.len() - j,
    ))]
    while j < new.len() {
        let e = new[j];
        proof! {
            assert(new@.take(j + 1).drop_last() =~= new@.take(j as int));
            assert(new@.take(j + 1).last() == e);
        }
        if last_named(e, old).is_none() {
            all.push(e);
        }
        proof! { assert(all@ =~= kept + added(old@, new@.take(j + 1))); }
        j += 1;
    }
    proof! {
        assert(new@.take(j as int) =~= new@);
        lemma_merged_distinct(old@, new@);
    }
    all
}

/// An entry of a file whose entries have a type of their own, with its name.
#[verus_verify]
struct Called<T> {
    name: String,
    entry: T,
}

/// [`merge_overrides`] for the entries of any file, `name` giving an entry's:
/// what `old` holds once the layer that holds `new` is read. No two entries of
/// one layer have one name: the reader of the file refuses that.
#[must_use]
// unproved(pending #5360)
pub fn merge_by_name<T: Clone>(old: Vec<T>, new: Vec<T>, name: fn(&T) -> &str) -> Vec<T> {
    let called = |entries: Vec<T>| -> Vec<Called<T>> {
        entries
            .into_iter()
            .map(|entry| Called {
                name: name(&entry).to_owned(),
                entry,
            })
            .collect()
    };
    let (old, new) = (called(old), called(new));
    let (old, new): (Vec<&Called<T>>, Vec<&Called<T>>) =
        (old.iter().collect(), new.iter().collect());
    merge_overrides(&old, &new)
        .into_iter()
        .map(|called| called.entry.clone())
        .collect()
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// An entry that layers merge by its name.
pub trait Named {
    /// Its name.
    spec fn called(&self) -> Seq<char>;

    /// Whether two entries have the same name.
    fn same_name(&self, other: &Self) -> (r: bool)
        ensures
            r == (self.called() == other.called()),
    ;
}

impl<T> Named for Called<T> {
    closed spec fn called(&self) -> Seq<char> {
        self.name@
    }

    fn same_name(&self, other: &Self) -> bool {
        self.name == other.name
    }
}

/// One segment: `*` is any run of characters, none too, `?` is one character,
/// any other character is itself.
pub open spec fn segment_matches(p: Seq<char>, t: Seq<char>) -> bool {
    glob::glob(p, t, '*', Some('?'))
}

/// A segment that is exactly `**` is any run of whole segments, none too. Any
/// other segment matches one.
pub open spec fn path_matches(p: Seq<Seq<char>>, t: Seq<Seq<char>>) -> bool
    decreases p.len() + t.len(),
{
    if p.len() == 0 {
        t.len() == 0
    } else if p[0] == seq!['*', '*'] {
        path_matches(p.skip(1), t) || (t.len() > 0 && path_matches(p, t.skip(1)))
    } else {
        t.len() > 0 && segment_matches(p[0], t[0]) && path_matches(p.skip(1), t.skip(1))
    }
}

/// The segments of a path: the texts between its slashes.
pub open spec fn segments(s: Seq<char>) -> Seq<Seq<char>>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![s]
    } else if s.last() == '/' {
        segments(s.drop_last()).push(Seq::empty())
    } else {
        let r = segments(s.drop_last());
        r.drop_last().push(r.last().push(s.last()))
    }
}

/// The characters of each text.
pub open spec fn texts(v: Seq<Text>) -> Seq<Seq<char>> {
    v.map_values(|t: Text| t@)
}

/// The row that `glob::before` gives is the row of `path_matches`, from place
/// `j` on.
proof fn lemma_row(
    p: Seq<Seq<char>>,
    t: Seq<Seq<char>>,
    fits: Seq<bool>,
    after: Seq<bool>,
    row: Seq<bool>,
    j: int,
)
    requires
        p.len() > 0,
        fits.len() == t.len(),
        after.len() == t.len() + 1,
        row.len() == t.len() + 1,
        0 <= j <= t.len() + 1,
        forall|k: int|
            0 <= k < t.len() ==> p[0] == seq!['*', '*'] || #[trigger] fits[k] == segment_matches(
                p[0],
                t[k],
            ),
        forall|k: int|
            0 <= k <= t.len() ==> #[trigger] after[k] == path_matches(p.skip(1), t.skip(k)),
        forall|k: int|
            0 <= k < row.len() ==> #[trigger] row[k] == if p[0] == seq!['*', '*'] {
                after[k] || (k < t.len() && row[k + 1])
            } else {
                k < t.len() && fits[k] && after[k + 1]
            },
    ensures
        forall|k: int| j <= k <= t.len() ==> #[trigger] row[k] == path_matches(p, t.skip(k)),
    decreases t.len() + 1 - j,
{
    if j <= t.len() {
        lemma_row(p, t, fits, after, row, j + 1);
        let rest = t.skip(j);
        if j < t.len() {
            assert(rest[0] == t[j]);
            assert(rest.skip(1) =~= t.skip(j + 1));
            assert(p[0] == seq!['*', '*'] || fits[j] == segment_matches(p[0], t[j]));
            assert(after[j + 1] == path_matches(p.skip(1), t.skip(j + 1)));
        }
        assert(after[j] == path_matches(p.skip(1), rest));
        assert(row[j] == path_matches(p, rest));
    }
}

impl Conditions {
    /// The values of a key, when it is written.
    pub open spec fn get(self, k: Key) -> Option<Vec<Text>> {
        match k {
            Key::Kinds => self.kinds,
            Key::Paths => self.paths,
            Key::ObjectivePriority => self.objective_priority,
            Key::Platforms => self.platforms,
            Key::Tenants => self.tenants,
            Key::Severity => self.severity,
            Key::Status => self.status,
            Key::Flags => self.flags,
            Key::Uses => self.uses,
        }
    }

    /// Whether a key is written.
    pub open spec fn sets(self, k: Key) -> bool {
        self.get(k) is Some
    }

    /// The values of a key that is written.
    pub open spec fn of(self, k: Key) -> Seq<Text> {
        self.get(k)->0@
    }
}

impl Object {
    /// What the object, or its block `b`, has under a key. Without a block, a
    /// block's key is an empty list.
    pub open spec fn of(self, b: int, k: Key) -> Seq<Text> {
        match k {
            Key::Kinds => self.kinds@,
            Key::Paths => self.paths@,
            Key::ObjectivePriority => self.objective_priority@,
            _ => if 0 <= b < self.blocks.len() {
                let x = self.blocks[b];
                match k {
                    Key::Platforms => x.platforms@,
                    Key::Tenants => x.tenants@,
                    Key::Severity => x.severity@,
                    Key::Status => x.status@,
                    Key::Flags => x.flags@,
                    _ => x.uses@,
                }
            } else {
                Seq::empty()
            },
        }
    }
}

/// The blocks a finding is judged by: its own; for a finding on the whole
/// object every block; and the object alone, as block 0, when it has none.
pub open spec fn candidate(o: Object, block: Option<usize>, b: int) -> bool {
    match block {
        Some(i) => b == i,
        None => 0 <= b < o.blocks.len() || (o.blocks.len() == 0 && b == 0),
    }
}

/// Paths are matched as patterns. Every other key compares whole texts, letter
/// case included.
pub open spec fn value_meets(k: Key, want: Seq<char>, have: Seq<char>) -> bool {
    if k == Key::Paths {
        path_matches(segments(want), segments(have))
    } else {
        want == have
    }
}

/// A key matches when one of its values does.
pub open spec fn meets(k: Key, want: Seq<Text>, have: Seq<Text>) -> bool {
    exists|i: int, j: int|
        0 <= i < want.len() && 0 <= j < have.len() && #[trigger] value_meets(k, want[i]@, have[j]@)
}

/// Every key that is written matches.
pub open spec fn block_meets(want: Conditions, o: Object, b: int) -> bool {
    forall|k: Key| #[trigger] want.sets(k) ==> meets(k, want.of(k), o.of(b, k))
}

/// An entry applies when one block, or the finding's own, meets every key.
pub open spec fn applying(want: Conditions, o: Object, block: Option<usize>) -> bool {
    exists|b: int| #[trigger] candidate(o, block, b) && block_meets(want, o, b)
}

/// Whether a key matches, or is not written.
spec fn fine(want: Conditions, o: Object, b: int, k: Key) -> bool {
    want.sets(k) ==> meets(k, want.of(k), o.of(b, k))
}

/// Every key is one of the nine.
proof fn lemma_every_key(want: Conditions, o: Object, b: int)
    ensures
        block_meets(want, o, b) == (fine(want, o, b, Key::Kinds) && fine(want, o, b, Key::Paths)
            && fine(want, o, b, Key::ObjectivePriority) && fine(want, o, b, Key::Platforms) && fine(
            want,
            o,
            b,
            Key::Tenants,
        ) && fine(want, o, b, Key::Severity) && fine(want, o, b, Key::Status) && fine(
            want,
            o,
            b,
            Key::Flags,
        ) && fine(want, o, b, Key::Uses)),
{
    if block_meets(want, o, b) {
        assert forall|k: Key| fine(want, o, b, k) by {
            assert(want.sets(k) ==> meets(k, want.of(k), o.of(b, k)));
        }
    }
}

/// No two entries of a list have one name.
pub open spec fn distinct_names<T: Named>(s: Seq<&T>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() ==> (#[trigger] s[i]).called() != (#[trigger] s[j]).called()
}

/// Whether an entry of the list has the name.
pub open spec fn name_in<T: Named>(s: Seq<&T>, n: Seq<char>) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).called() == n
}

/// The entry of `new` with this name, or the old one.
pub open spec fn replaced<'a, T: Named>(e: &'a T, new: Seq<&'a T>) -> &'a T
    decreases new.len(),
{
    if new.len() == 0 {
        e
    } else if new.last().called() == e.called() {
        new.last()
    } else {
        replaced(e, new.drop_last())
    }
}

/// The entries of `new` whose name `old` does not have, in `new`'s order.
pub open spec fn added<'a, T: Named>(old: Seq<&'a T>, new: Seq<&'a T>) -> Seq<&'a T>
    decreases new.len(),
{
    if new.len() == 0 {
        Seq::empty()
    } else if name_in(old, new.last().called()) {
        added(old, new.drop_last())
    } else {
        added(old, new.drop_last()).push(new.last())
    }
}

/// Two layers as one list.
pub open spec fn merged<'a, T: Named>(old: Seq<&'a T>, new: Seq<&'a T>) -> Seq<&'a T> {
    old.map_values(|e: &'a T| replaced(e, new)) + added(old, new)
}

/// What replaces an entry has its name.
proof fn lemma_replaced_name<'a, T: Named>(e: &'a T, new: Seq<&'a T>)
    ensures
        replaced(e, new).called() == e.called(),
    decreases new.len(),
{
    if new.len() > 0 && new.last().called() != e.called() {
        lemma_replaced_name(e, new.drop_last());
    }
}

/// An added entry is one of `new`, `old` has none of its name, and no two of
/// them have one name.
proof fn lemma_added<'a, T: Named>(old: Seq<&'a T>, new: Seq<&'a T>)
    requires
        distinct_names(new),
    ensures
        distinct_names(added(old, new)),
        forall|i: int|
            0 <= i < added(old, new).len() ==> !name_in(
                old,
                (#[trigger] added(old, new)[i]).called(),
            ) && name_in(new, added(old, new)[i].called()),
    decreases new.len(),
{
    if new.len() > 0 {
        let less = new.drop_last();
        lemma_added(old, less);
        let all = added(old, new);
        let some = added(old, less);
        assert forall|i: int| 0 <= i < some.len() implies name_in(
            new,
            (#[trigger] some[i]).called(),
        ) && some[i].called() != new.last().called() by {
            let k = choose|k: int|
                0 <= k < less.len() && (#[trigger] less[k]).called() == some[i].called();
            assert(new[k] == less[k]);
        }
        assert(new[new.len() - 1] == new.last());
        assert forall|i: int| 0 <= i < all.len() implies !name_in(old, (#[trigger] all[i]).called())
            && name_in(new, all[i].called()) by {
            if i < some.len() {
                assert(all[i] == some[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < all.len() implies (#[trigger] all[i]).called()
            != (#[trigger] all[j]).called() by {
            assert(all[i] == some[i]);
            if j < some.len() {
                assert(all[j] == some[j]);
            }
        }
    }
}

/// The merged list has every name once.
proof fn lemma_merged_distinct<'a, T: Named>(old: Seq<&'a T>, new: Seq<&'a T>)
    requires
        distinct_names(old),
        distinct_names(new),
    ensures
        distinct_names(merged(old, new)),
{
    let all = merged(old, new);
    lemma_added(old, new);
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies (#[trigger] all[i]).called() != (
    #[trigger] all[j]).called() by {
        if i < old.len() {
            lemma_replaced_name(old[i], new);
            if j < old.len() {
                lemma_replaced_name(old[j], new);
            } else {
                assert(all[j] == added(old, new)[j - old.len()]);
            }
        } else {
            assert(all[i] == added(old, new)[i - old.len()]);
            assert(all[j] == added(old, new)[j - old.len()]);
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn some(values: &[&str]) -> Vec<Text> {
        values.iter().map(|value| text(value)).collect()
    }

    fn path(pattern: &str, path: &str) -> bool {
        match_path(&split(&text(pattern)), &split(&text(path)))
    }

    #[test]
    fn a_path_is_split_at_its_slashes() {
        assert_eq!(split(&text("a/bc/d")), some(&["a", "bc", "d"]));
        assert_eq!(split(&text("")), some(&[""]));
        assert_eq!(split(&text("/a/")), some(&["", "a", ""]));
    }

    #[test]
    fn a_pattern_matches_a_path_folder_by_folder() {
        for (pattern, of, expected) in [
            ("objects/**", "objects/rules/a.yaml", true),
            ("objects/**", "objects", true),
            ("**", "a/b", true),
            ("**/a.yaml", "a.yaml", true),
            ("objects/**/a.yaml", "objects/a.yaml", true),
            ("objects/**/a.yaml", "objects/x/y/a.yaml", true),
            ("objects/**/a.yaml", "objects/x/y/b.yaml", false),
            // `*` stays in its folder, and `**` counts only as a whole part.
            ("objects/*", "objects/rules/a.yaml", false),
            ("objects/a**", "objects/ab/c", false),
            ("objects/a**", "objects/abc", true),
            ("objects/*.yaml", "objects/a.yaml", true),
            ("objects/?.yaml", "objects/é.yaml", true),
            ("objects/?.yaml", "objects/ab.yaml", false),
            ("objects/[SEN]*.yaml", "objects/[SEN]a.yaml", true),
            ("objects/[SEN]*.yaml", "objects/Sa.yaml", false),
            ("Objects/**", "objects/a", false),
        ] {
            assert_eq!(path(pattern, of), expected, "{pattern} {of}");
        }
    }

    fn block(platform: &str, status: &str) -> Block {
        Block {
            platforms: some(&[platform]),
            tenants: some(&["soc", "lab"]),
            severity: some(&["High"]),
            status: some(&[status]),
            flags: some(&["noisy"]),
            uses: some(&["join"]),
        }
    }

    fn rule() -> Object {
        Object {
            kinds: some(&["rule"]),
            paths: some(&["objects/rules/a.yaml"]),
            objective_priority: some(&["High"]),
            blocks: vec![
                block("sentinel", "PRODUCTION"),
                block("splunk", "DEVELOPMENT"),
            ],
        }
    }

    type Slot = fn(&mut Conditions) -> &mut Option<Vec<Text>>;

    /// Every key, with a value the first block meets and one it does not.
    const KEYS: [(Slot, &str, &str); 9] = [
        (|c| &mut c.kinds, "rule", "threat"),
        (|c| &mut c.paths, "objects/**", "drafts/**"),
        (|c| &mut c.objective_priority, "High", "high"),
        (|c| &mut c.platforms, "sentinel", "elastic"),
        (|c| &mut c.tenants, "lab", "la"),
        (|c| &mut c.severity, "High", "Low"),
        (|c| &mut c.status, "PRODUCTION", "production"),
        (|c| &mut c.flags, "noisy", "new"),
        (|c| &mut c.uses, "join", "sequence"),
    ];

    #[test]
    fn each_key_that_is_written_must_match_and_one_of_its_values_is_enough() {
        for (at, (slot, yes, no)) in KEYS.into_iter().enumerate() {
            let on = |values: &[&str], block| {
                let mut want = Conditions::default();
                *slot(&mut want) = Some(some(values));
                applies(&want, &rule(), block)
            };
            assert!(on(&[yes], Some(0)), "key {at}");
            assert!(on(&[no, yes], Some(0)), "key {at}");
            assert!(!on(&[no], Some(0)), "key {at}");
            assert!(!on(&[], Some(0)), "key {at}");
            // Without a match on this key, the others do not help.
            let mut all = Conditions::default();
            for (other, (slot, yes, no)) in KEYS.into_iter().enumerate() {
                *slot(&mut all) = Some(some(&[if other == at { no } else { yes }]));
            }
            assert!(!applies(&all, &rule(), Some(0)), "key {at}");
        }
        assert!(applies(&Conditions::default(), &rule(), Some(1)));
    }

    #[test]
    fn a_finding_on_the_object_needs_one_block_that_meets_every_key() {
        let want = |platform: &str, status: &str| Conditions {
            platforms: Some(some(&[platform])),
            status: Some(some(&[status])),
            ..Conditions::default()
        };
        assert!(applies(&want("splunk", "DEVELOPMENT"), &rule(), None));
        assert!(!applies(&want("splunk", "PRODUCTION"), &rule(), None));
        assert!(!applies(&want("splunk", "DEVELOPMENT"), &rule(), Some(0)));
        assert!(applies(&want("splunk", "DEVELOPMENT"), &rule(), Some(1)));
    }

    #[test]
    fn an_object_without_a_block_has_only_its_own_keys() {
        let threat = Object {
            blocks: Vec::new(),
            ..rule()
        };
        for (at, (slot, yes, _)) in KEYS.into_iter().enumerate() {
            let mut want = Conditions::default();
            *slot(&mut want) = Some(some(&[yes]));
            assert_eq!(applies(&want, &threat, None), at < 3, "key {at}");
        }
        assert!(applies(&Conditions::default(), &threat, None));
    }

    #[test]
    fn a_layer_replaces_an_entry_in_its_place_and_adds_the_others_after_it() {
        let merged = |old: &[(&'static str, u8)], new: &[(&'static str, u8)]| {
            merge_by_name(old.to_vec(), new.to_vec(), |entry| entry.0)
        };
        assert_eq!(
            merged(
                &[("a", 1), ("b", 1), ("c", 1)],
                &[("d", 2), ("b", 2), ("e", 2)]
            ),
            [("a", 1), ("b", 2), ("c", 1), ("d", 2), ("e", 2)]
        );
        assert_eq!(merged(&[], &[("a", 2)]), [("a", 2)]);
        assert_eq!(merged(&[("a", 1)], &[]), [("a", 1)]);
        assert_eq!(merged(&[("a", 1)], &[("A", 2)]), [("a", 1), ("A", 2)]);
    }
}
