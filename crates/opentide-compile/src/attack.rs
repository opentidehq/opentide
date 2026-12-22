//! MITRE ATT&CK for the compilers: the techniques a rule inherits through its
//! detection model, and the `att&ck` vocabulary's names, links and stages.

use indexmap::IndexMap;

use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::{Entry, Vocabularies, Vocabulary};
use opentide_workspace::Index;
use vstd::hash_set::{HashSetWithView, StringHashSet};
use vstd::prelude::*;

/// The vocabulary field of ATT&CK techniques.
pub const ATTACK: &str = "att&ck";

/// Why the resolver could not finish: an object it walked lacks a key the walk
/// requires (an objective's `objective`, a threat's `threat` or
/// `threat.mitre_attack`). The string is the missing key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MissingKey(pub String);

/// The strings of a sequence node; anything else is no strings.
fn strings(node: Option<Node<'_>>) -> Vec<String> {
    match node.map(Node::value) {
        Some(Value::Seq(items)) => items
            .iter()
            .filter_map(|item| match item.value() {
                Value::Str(text) => Some(text.to_string()),
                Value::Int(integer) => Some(integer.to_string()),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The techniques `uuid` resolves to: a rule's through its detection model, a
/// signal's through its objective, an objective's own `mitre_attack` or else
/// its threats', a threat's `mitre_attack`; each list de-duplicated in order.
/// An object the index does not hold resolves to none.
pub fn techniques(index: &Index, uuid: &str) -> Result<Vec<String>, MissingKey> {
    Resolver::new(index).techniques(uuid)
}

/// Resolves techniques over one index ([`techniques`]): built once, then
/// asked for each object, so a run that resolves every object counts the
/// index's objects once.
pub struct Resolver<'i> {
    objects: Indexed<'i>,
}

impl<'i> Resolver<'i> {
    /// The resolver of `index`.
    pub fn new(index: &'i Index) -> Self {
        Self {
            objects: Indexed::new(index),
        }
    }

    /// The techniques `uuid` resolves to ([`techniques`]).
    ///
    /// # Errors
    ///
    /// [`MissingKey`]: an object the walk reads lacks a key it requires.
    pub fn techniques(&self, uuid: &str) -> Result<Vec<String>, MissingKey> {
        match self.objects.find(uuid) {
            Some(root) => walk(&self.objects, self.objects.count, root).map_err(MissingKey),
            None => Ok(Vec::new()),
        }
    }
}

/// What a walk reads of one object ([`Objects::read`]).
#[verus_verify]
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Read {
    /// The techniques the object names itself.
    pub techniques: Vec<String>,
    /// The objects it links to, by position, in order.
    pub links: Vec<usize>,
    /// The key the walk requires that the object lacks.
    pub missing: Option<String>,
}

/// The index's objects by position: each family's, in order, then the
/// signals. What it reads is out of Verus's reach (`Node`, `IndexMap`):
/// trusted, docs/internal/proofs.md.
#[verus_verify(external_body)]
struct Indexed<'i> {
    index: &'i Index,
    /// How many objects there are, counted once.
    count: usize,
}

/// The techniques of the objects `root` reaches through their links: each
/// object entered once, at the first link that reaches it, in the order a
/// depth-first walk of the links meets them; each technique once, where it
/// is first met. `Err` names the key the first object entered that lacks
/// one is missing. Positions from `count` on are not objects.
///
/// Proved (#2653): the result is `result_of` a walk from `root` over what
/// `objects` hold (`reads_of`, so no walk that reads less passes): it reads
/// each object at most once (so at most `count` reads, whatever the links:
/// cycles, an object linked twice), every object it enters is linked from
/// one entered before, and every object an entered one links to is entered,
/// so the techniques are exactly those the objects reachable from `root`
/// name, each once. It ends on any links (`decreases`: the objects not
/// entered, then the links waiting).
///
/// The work bound (#2653): the reads, in order, are `entered` (`log`, a
/// ghost record of each `Objects::read`), which has no duplicates and
/// at most `count` entries: each object is read at most once.
#[expect(
    clippy::too_many_lines,
    reason = "the proof's steps are most of its lines"
)]
#[verus_spec(r =>
    with
        Tracked(log): Tracked<&mut Seq<usize>>
    ensures
        exists|entered: Seq<usize>| #[trigger]
            result_of(root, count, entered, reads_of(objects, entered), r) && *final(log) == *old(
                log,
            ) + entered,
)]
pub fn walk_logged<O: Objects>(
    objects: &O,
    count: usize,
    root: usize,
) -> Result<Vec<String>, String> {
    // The objects entered: a set, so a walk costs what it reads, not the
    // index's size (a `Vec<bool>` of `count` made `generate` quadratic).
    let mut marks: HashSetWithView<usize> = HashSetWithView::new();
    let mut stack: Vec<usize> = Vec::new();
    stack.push(root);
    let mut seen = StringHashSet::new();
    let mut found: Vec<String> = Vec::new();
    proof_decl! { let ghost mut entered: Seq<usize> = Seq::empty(); }
    proof_decl! { let ghost mut reads: Seq<Read> = Seq::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            marks.well_formed(),
            walked(root, count, entered, reads),
            reads == reads_of(objects, entered),
            *log == *old(log) + entered,
            forall|p: usize| #[trigger] marks@.contains(p) <==> entered.contains(p),
            forall|k: int| 0 <= k < reads.len() ==> (#[trigger] reads[k]).missing is None,
            forall|i: int| 0 <= i < stack@.len() ==> waits(root, reads, #[trigger] stack@[i]),
            forall|k: int, m: int|
                0 <= k < reads.len() && 0 <= m < reads[k].links@.len()
                    && #[trigger] reads[k].links@[m] < count ==> entered.contains(
                    reads[k].links@[m],
                ) || stack@.contains(reads[k].links@[m]),
            entered.len() == 0 ==> stack@.len() <= 1,
            root < count && entered.len() == 0 ==> stack@ == seq![root],
            seen.well_formed(),
            distinct(found@),
            forall|t: Seq<char>|
                #![trigger seen@.contains(t)]
                #![trigger holds(found@, t)]
                seen@.contains(t) <==> holds(found@, t),
            forall|t: Seq<char>|
                #![trigger seen@.contains(t)]
                #![trigger named(reads, t)]
                seen@.contains(t) <==> named(reads, t),
        decreases count - entered.len(), stack@.len(),
    ))]
    while !stack.is_empty() {
        proof_decl! { let ghost before = stack@; }
        let at = match stack.pop() {
            Some(at) => at,
            None => root,
        };
        proof! { assert(stack@ == before.drop_last()); }
        if at < count && !marks.contains(&at) {
            marks.insert(at);
            let read = verus_exec_expr!(objects.read(at, Tracked(&mut *log)));
            proof_decl! { let ghost old_entered = entered; }
            proof_decl! { let ghost old_reads = reads; }
            proof! {
                assert(waits(root, reads, before[before.len() - 1]));
                lemma_enter(root, count, entered, reads, at, read);
                assert(reads_of(objects, entered.push(at)) =~= reads.push(read));
                assert(*old(log) + entered.push(at) =~= (*old(log) + entered).push(at));
                entered = entered.push(at);
                reads = reads.push(read);
                assert forall|p: usize| #[trigger] marks@.contains(p) <==> entered.contains(p) by {
                    if p == at {
                        assert(entered[entered.len() - 1] == at);
                    } else if old_entered.contains(p) {
                        let k = choose|k: int| 0 <= k < old_entered.len() && old_entered[k] == p;
                        assert(entered[k] == p);
                    } else if entered.contains(p) {
                        let k = choose|k: int| 0 <= k < entered.len() && entered[k] == p;
                        assert(old_entered[k] == p);
                    }
                }
            }
            if let Some(key) = &read.missing {
                let r = Err(key.clone());
                proof! {
                    assert forall|k: int| 0 <= k < reads.len() - 1 implies (
                    #[trigger] reads[k]).missing is None by {
                        assert(reads[k] == old_reads[k]);
                    }
                    assert(result_of(root, count, entered, reads, r));
                }
                return r;
            }
            proof! {
                assert forall|k: int| 0 <= k < reads.len() implies (
                #[trigger] reads[k]).missing is None by {
                    if k < old_reads.len() {
                        assert(reads[k] == old_reads[k]);
                    }
                }
            }
            let mut q = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= q <= read.techniques@.len(),
                    seen.well_formed(),
                    distinct(found@),
                    forall|t: Seq<char>|
                        #![trigger seen@.contains(t)]
                        #![trigger holds(found@, t)]
                        seen@.contains(t) <==> holds(found@, t),
                    forall|t: Seq<char>|
                        #![trigger seen@.contains(t)]
                        #![trigger names_within(read, q as int, t)]
                        seen@.contains(t) <==> (named(old_reads, t) || names_within(
                            read,
                            q as int,
                            t,
                        )),
                decreases read.techniques@.len() - q,
            ))]
            while q < read.techniques.len() {
                let technique = &read.techniques[q];
                proof_decl! { let ghost old_seen = seen@; }
                proof_decl! { let ghost old_found = found@; }
                if seen.contains(technique.as_str()) {
                    proof! { assert(seen@ =~= old_seen.insert(technique@)); }
                } else {
                    seen.insert(technique.clone());
                    found.push(technique.clone());
                    proof! {
                        assert(!holds(old_found, technique@));
                        assert forall|i: int, j: int| 0 <= i < j < found@.len() implies (
                        #[trigger] found@[i])@ != (#[trigger] found@[j])@ by {
                            assert(found@[i] == old_found[i]);
                            if j < old_found.len() {
                                assert(found@[j] == old_found[j]);
                            } else if found@[i]@ == technique@ {
                                assert(holds(old_found, technique@));
                            }
                        }
                        assert forall|t: Seq<char>| #[trigger]
                            seen@.contains(t) <==> holds(found@, t) by {
                            lemma_holds_push(old_found, *technique, t);
                        }
                    }
                }
                proof! {
                    assert(seen@ =~= old_seen.insert(technique@));
                    assert forall|t: Seq<char>| #[trigger]
                        seen@.contains(t) <==> (named(old_reads, t) || names_within(
                            read,
                            q + 1,
                            t,
                        )) by {
                        lemma_names_step(read, q as int, t);
                    }
                }
                q += 1;
            }
            proof! {
                assert forall|t: Seq<char>| #[trigger] seen@.contains(t) <==> named(reads, t) by {
                    lemma_named_push(old_reads, read, t);
                }
            }
            proof_decl! { let ghost popped = stack@; }
            let mut m = read.links.len();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    m <= read.links@.len(),
                    stack@.len() == popped.len() + (read.links@.len() - m),
                    forall|i: int| 0 <= i < popped.len() ==> #[trigger] stack@[i] == popped[i],
                    forall|i: int|
                        0 <= i < stack@.len() - popped.len() ==> #[trigger] stack@[popped.len() + i]
                            == read.links@[read.links@.len() - 1 - i],
                decreases m,
            ))]
            while m > 0 {
                m -= 1;
                stack.push(read.links[m]);
            }
            proof! {
                let last = reads.len() - 1;
                assert(reads[last] == read);
                assert forall|i: int| 0 <= i < stack@.len() implies waits(
                    root,
                    reads,
                    #[trigger] stack@[i],
                ) by {
                    if i < popped.len() {
                        assert(stack@[i] == before[i]);
                        assert(waits(root, old_reads, before[i]));
                        if old_reads.len() == 0 {
                            assert(before.len() <= 1);
                        } else {
                            let j = choose|j: int|
                                0 <= j < old_reads.len() && links_to(
                                    #[trigger] old_reads[j],
                                    before[i],
                                );
                            assert(reads[j] == old_reads[j]);
                        }
                    } else {
                        let n = i - popped.len();
                        let l = read.links@.len() - 1 - n;
                        assert(stack@[popped.len() + n] == read.links@[l]);
                        assert(links_to(reads[last], stack@[i]));
                    }
                }
                assert forall|k: int, l: int|
                    0 <= k < reads.len() && 0 <= l < reads[k].links@.len()
                        && #[trigger] reads[k].links@[l] < count implies entered.contains(
                    reads[k].links@[l],
                ) || stack@.contains(reads[k].links@[l]) by {
                    let target = reads[k].links@[l];
                    if k == last {
                        let n = read.links@.len() - 1 - l;
                        assert(stack@[popped.len() + n] == target);
                    } else {
                        assert(reads[k] == old_reads[k]);
                        if old_entered.contains(target) {
                            let e = choose|e: int|
                                0 <= e < old_entered.len() && old_entered[e] == target;
                            assert(entered[e] == target);
                        } else {
                            let i = choose|i: int| 0 <= i < before.len() && before[i] == target;
                            if i == before.len() - 1 {
                                assert(entered[entered.len() - 1] == target);
                            } else {
                                assert(stack@[i] == target);
                            }
                        }
                    }
                }
            }
        } else {
            proof! {
                assert forall|k: int, l: int|
                    0 <= k < reads.len() && 0 <= l < reads[k].links@.len()
                        && #[trigger] reads[k].links@[l] < count implies entered.contains(
                    reads[k].links@[l],
                ) || stack@.contains(reads[k].links@[l]) by {
                    let target = reads[k].links@[l];
                    if !entered.contains(target) {
                        let i = choose|i: int| 0 <= i < before.len() && before[i] == target;
                        if i == before.len() - 1 {
                            assert(marks@.contains(target));
                        } else {
                            assert(stack@[i] == target);
                        }
                    }
                }
                assert forall|i: int| 0 <= i < stack@.len() implies waits(
                    root,
                    reads,
                    #[trigger] stack@[i],
                ) by {
                    assert(stack@[i] == before[i]);
                }
            }
        }
    }
    let r = Ok(found);
    proof! {
        assert(closed(count, entered, reads));
        assert(result_of(root, count, entered, reads, r));
    }
    r
}

/// The techniques of the objects `root` reaches through their links
/// (`walk_logged`, its log of reads dropped).
#[verus_spec(r =>
    ensures
        exists|entered: Seq<usize>| #[trigger]
            result_of(root, count, entered, reads_of(objects, entered), r),
)]
pub fn walk<O: Objects>(objects: &O, count: usize, root: usize) -> Result<Vec<String>, String> {
    proof_decl! { let tracked mut log: Seq<usize> = Seq::tracked_empty(); }
    proof_with! { Tracked(&mut log) }
    walk_logged(objects, count, root)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// `Objects` and its impls stay here: Verus refuses `with` on trait methods.
/// Objects a walk reads, by position: `0` to below the count the walk is
/// given.
pub trait Objects {
    /// What the object at `at` holds: a function of `at`.
    spec fn object(&self, at: usize) -> Read;

    /// What the object at `at` holds and links to; `log` (ghost, erased
    /// from builds) records the read.
    fn read(&self, at: usize, Tracked(log): Tracked<&mut Seq<usize>>) -> (r: Read)
        ensures
            r == self.object(at),
            *final(log) == old(log).push(at),
    ;
}

/// What the objects `entered` hold, in order.
pub open spec fn reads_of<O: Objects>(objects: &O, entered: Seq<usize>) -> Seq<Read> {
    entered.map_values(|at: usize| objects.object(at))
}

/// Whether `read` links to the object at `at`.
pub open spec fn links_to(read: Read, at: usize) -> bool {
    exists|m: int| 0 <= m < read.links@.len() && #[trigger] read.links@[m] == at
}

/// Whether one of the first `q` techniques of `read` is `technique`.
pub open spec fn names_within(read: Read, q: int, technique: Seq<char>) -> bool {
    exists|m: int| 0 <= m < q && (#[trigger] read.techniques@[m])@ == technique
}

/// Whether `read` names the technique `technique`.
pub open spec fn names(read: Read, technique: Seq<char>) -> bool {
    names_within(read, read.techniques@.len() as int, technique)
}

/// Whether one of `reads` names `technique`.
pub open spec fn named(reads: Seq<Read>, technique: Seq<char>) -> bool {
    exists|k: int| 0 <= k < reads.len() && names(#[trigger] reads[k], technique)
}

/// Whether one of the objects read before the `k`th entered links to it.
pub open spec fn reached(entered: Seq<usize>, reads: Seq<Read>, k: int) -> bool {
    exists|j: int| 0 <= j < k && links_to(#[trigger] reads[j], entered[k])
}

/// Whether `entered`, where `reads[k]` is what reading `entered[k]` gave, is
/// a walk from `root` over `count` objects: each object once, the first
/// `root`, every later one linked from one entered before it.
pub open spec fn walked(root: usize, count: usize, entered: Seq<usize>, reads: Seq<Read>) -> bool {
    &&& entered.len() == reads.len()
    &&& entered.len() <= count
    &&& entered.no_duplicates()
    &&& forall|k: int| 0 <= k < entered.len() ==> #[trigger] entered[k] < count
    &&& entered.len() > 0 ==> entered[0] == root
    &&& forall|k: int| 0 < k < entered.len() ==> #[trigger] reached(entered, reads, k)
}

/// Whether every object below `count` that one of `reads` links to is entered.
pub open spec fn closed(count: usize, entered: Seq<usize>, reads: Seq<Read>) -> bool {
    forall|k: int, m: int|
        0 <= k < reads.len() && 0 <= m < reads[k].links@.len() && #[trigger] reads[k].links@[m]
            < count ==> entered.contains(reads[k].links@[m])
}

/// Whether no two of `found` are the same text.
pub open spec fn distinct(found: Seq<String>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < found.len() ==> (#[trigger] found[i])@ != (#[trigger] found[j])@
}

/// Whether `found` holds `technique`.
pub open spec fn holds(found: Seq<String>, technique: Seq<char>) -> bool {
    exists|i: int| 0 <= i < found.len() && (#[trigger] found[i])@ == technique
}

/// What `walk` returns for the walk `entered`, `reads`: the techniques the
/// objects entered name, each once, with every link below `count` entered
/// (`closed`) and `root` among them; or the key the last object entered
/// lacks, every one before it lacking none.
pub open spec fn result_of(
    root: usize,
    count: usize,
    entered: Seq<usize>,
    reads: Seq<Read>,
    r: Result<Vec<String>, String>,
) -> bool {
    &&& walked(root, count, entered, reads)
    &&& match r {
        Ok(found) => {
            &&& root < count ==> entered.len() > 0
            &&& closed(count, entered, reads)
            &&& forall|k: int| 0 <= k < reads.len() ==> (#[trigger] reads[k]).missing is None
            &&& distinct(found@)
            &&& forall|t: Seq<char>|
                #![trigger holds(found@, t)]
                #![trigger named(reads, t)]
                holds(found@, t) <==> named(reads, t)
        },
        Err(key) => {
            &&& entered.len() > 0
            &&& reads.last().missing == Some(key)
            &&& forall|k: int| 0 <= k < reads.len() - 1 ==> (#[trigger] reads[k]).missing is None
        },
    }
}

/// Whether the position `waiting` on the stack is the root, before any
/// object is entered, or a link of an object entered.
pub open spec fn waits(root: usize, reads: Seq<Read>, waiting: usize) -> bool {
    (reads.len() == 0 && waiting == root) || exists|j: int|
        0 <= j < reads.len() && links_to(#[trigger] reads[j], waiting)
}

/// Distinct positions below `count` are at most `count`.
proof fn lemma_fit(entered: Seq<usize>, count: usize)
    requires
        entered.no_duplicates(),
        forall|k: int| 0 <= k < entered.len() ==> #[trigger] entered[k] < count,
    ensures
        entered.len() <= count,
{
    let ints = entered.map_values(|p: usize| p as int);
    assert(ints.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < ints.len() && 0 <= j < ints.len() && i != j implies ints[i] != ints[j] by {
            assert(entered[i] != entered[j]);
        }
    }
    ints.unique_seq_to_set();
    let range = vstd::set_lib::set_int_range(0, count as int);
    vstd::set_lib::lemma_int_range(0, count as int);
    assert(ints.to_set().subset_of(range)) by {
        assert forall|x: int| #[trigger] ints.to_set().contains(x) implies range.contains(x) by {
            let k = choose|k: int| 0 <= k < ints.len() && #[trigger] ints[k] == x;
            assert(entered[k] < count);
        }
    }
    vstd::set_lib::lemma_len_subset(ints.to_set(), range);
}

/// Entering `at`, waiting and not yet entered, keeps the walk a walk.
proof fn lemma_enter(
    root: usize,
    count: usize,
    entered: Seq<usize>,
    reads: Seq<Read>,
    at: usize,
    read: Read,
)
    requires
        walked(root, count, entered, reads),
        at < count,
        !entered.contains(at),
        waits(root, reads, at),
    ensures
        walked(root, count, entered.push(at), reads.push(read)),
{
    let next = entered.push(at);
    let after = reads.push(read);
    assert forall|i: int, j: int|
        0 <= i < next.len() && 0 <= j < next.len() && i != j implies next[i] != next[j] by {
        if i == entered.len() as int {
            assert(next[j] == entered[j]);
        } else if j == entered.len() as int {
            assert(next[i] == entered[i]);
        } else {
            assert(next[i] == entered[i] && next[j] == entered[j]);
        }
    }
    assert(forall|k: int| 0 <= k < next.len() ==> #[trigger] next[k] < count) by {
        assert forall|k: int| 0 <= k < next.len() implies #[trigger] next[k] < count by {
            if k < entered.len() {
                assert(next[k] == entered[k]);
            }
        }
    }
    lemma_fit(next, count);
    assert forall|k: int| 0 < k < next.len() implies #[trigger] reached(next, after, k) by {
        if k < entered.len() {
            assert(reached(entered, reads, k));
            let j = choose|j: int| 0 <= j < k && links_to(#[trigger] reads[j], entered[k]);
            assert(after[j] == reads[j]);
            assert(next[k] == entered[k]);
        } else {
            let j = choose|j: int| 0 <= j < reads.len() && links_to(#[trigger] reads[j], at);
            assert(after[j] == reads[j]);
        }
    }
}

/// A read pushed names what it names, and what the reads before named.
proof fn lemma_named_push(reads: Seq<Read>, read: Read, technique: Seq<char>)
    ensures
        named(reads.push(read), technique) <==> named(reads, technique) || names(read, technique),
{
    let after = reads.push(read);
    if named(reads, technique) {
        let k = choose|k: int| 0 <= k < reads.len() && names(#[trigger] reads[k], technique);
        assert(after[k] == reads[k]);
    }
    if names(read, technique) {
        assert(after[reads.len() as int] == read);
    }
    if named(after, technique) {
        let k = choose|k: int| 0 <= k < after.len() && names(#[trigger] after[k], technique);
        if k < reads.len() {
            assert(after[k] == reads[k]);
        }
    }
}

/// A text pushed is held, and so is what was held before.
proof fn lemma_holds_push(found: Seq<String>, text: String, technique: Seq<char>)
    ensures
        holds(found.push(text), technique) <==> holds(found, technique) || text@ == technique,
{
    let after = found.push(text);
    if holds(found, technique) {
        let i = choose|i: int| 0 <= i < found.len() && (#[trigger] found[i])@ == technique;
        assert(after[i] == found[i]);
    }
    if text@ == technique {
        assert(after[found.len() as int] == text);
    }
    if holds(after, technique) {
        let i = choose|i: int| 0 <= i < after.len() && (#[trigger] after[i])@ == technique;
        if i < found.len() {
            assert(after[i] == found[i]);
        }
    }
}

/// One technique more of `read`.
proof fn lemma_names_step(read: Read, q: int, technique: Seq<char>)
    requires
        0 <= q < read.techniques@.len(),
    ensures
        names_within(read, q + 1, technique) <==> names_within(read, q, technique)
            || read.techniques@[q]@ == technique,
{
    if names_within(read, q + 1, technique) {
        let m = choose|m: int| 0 <= m < q + 1 && (#[trigger] read.techniques@[m])@ == technique;
    }
}

/// What the index's object at `at` holds, as [`Indexed::read`] reads it:
/// not modelled.
uninterp spec fn indexed_object(objects: &Indexed<'_>, at: usize) -> Read;

impl Objects for Indexed<'_> {
    closed spec fn object(&self, at: usize) -> Read {
        indexed_object(self, at)
    }

    /// Trusted: a function of `at` (it reads the index, which nothing
    /// changes during a walk).
    #[verifier::external_body]
    fn read(&self, at: usize, Tracked(log): Tracked<&mut Seq<usize>>) -> (r: Read) {
        self.read_object(at)
    }
}

} // verus!

impl<'i> Indexed<'i> {
    /// The objects of `index`.
    fn new(index: &'i Index) -> Self {
        let count = index.objects.values().map(IndexMap::len).sum::<usize>() + index.signals.len();
        Self { index, count }
    }

    /// The position of `uuid`, in any case (UUIDs compare without regard to case, RFC 0011): in
    /// the first family that files it (`get_type`), else among the signals. One folded lookup
    /// for each, never a scan ([`Index::object`], [`Index::signal`]).
    fn find(&self, uuid: &str) -> Option<usize> {
        let mut offset = 0;
        for (family, objects) in &self.index.objects {
            if let Some(object) = self.index.object(family, uuid)
                && let Some(at) = objects.get_index_of(object.uuid.as_str())
            {
                return Some(offset + at);
            }
            offset += objects.len();
        }
        let signal = self.index.signal(uuid)?;
        self.index
            .signals
            .get_index_of(signal.uuid.as_str())
            .map(|at| offset + at)
    }

    /// The family, UUID and body of the object at `at`; no body when its
    /// document is empty.
    fn at(&self, mut at: usize) -> Option<(&str, &str, Option<Node<'_>>)> {
        for (family, objects) in &self.index.objects {
            if let Some((uuid, object)) = objects.get_index(at) {
                return Some((family.as_str(), uuid.as_str(), object.root()));
            }
            at -= objects.len();
        }
        self.index
            .signals
            .get_index(at)
            .map(|(uuid, signal)| ("signal", uuid.as_str(), Some(signal.node.node())))
    }

    /// The positions of the objects `uuids` names; one the index does not
    /// hold resolves to nothing, so it is left out.
    fn links<'u>(&self, uuids: impl IntoIterator<Item = &'u str>) -> Vec<usize> {
        uuids
            .into_iter()
            .filter_map(|uuid| self.find(uuid))
            .collect()
    }
}

impl Indexed<'_> {
    /// What the object at `at` holds and links to ([`Objects::read`]).
    fn read_object(&self, at: usize) -> Read {
        let Some((family, uuid, Some(body))) = self.at(at) else {
            return Read::default();
        };
        let missing = |key: &str| Read {
            missing: Some(key.to_owned()),
            ..Read::default()
        };
        match family {
            "rule" => {
                let parent = body
                    .get("detection_model")
                    .filter(|node| opentide_workspace::index::holds_name(*node))
                    .and_then(|parent| parent.as_str());
                Read {
                    links: self.links(parent),
                    ..Read::default()
                }
            }
            "objective" => {
                let Some(objective) = body.get("objective") else {
                    return missing("objective");
                };
                let attack = objective.get("mitre_attack");
                if attack.is_some_and(
                    |attack| matches!(attack.value(), Value::Seq(items) if !items.is_empty()),
                ) {
                    Read {
                        techniques: strings(attack),
                        ..Read::default()
                    }
                } else if let Some(Value::Seq(threats)) = objective.get("threats").map(Node::value)
                {
                    Read {
                        links: self.links(threats.iter().filter_map(|threat| threat.as_str())),
                        ..Read::default()
                    }
                } else {
                    Read::default()
                }
            }
            "signal" => {
                let owner = self
                    .index
                    .signals
                    .get(uuid)
                    .map(|signal| signal.owner.as_str());
                Read {
                    links: self.links(owner),
                    ..Read::default()
                }
            }
            "threat" => {
                let Some(threat) = body.get("threat") else {
                    return missing("threat");
                };
                let Some(attack) = threat.get("mitre_attack") else {
                    return missing("mitre_attack");
                };
                Read {
                    techniques: strings(Some(attack)),
                    ..Read::default()
                }
            }
            _ => Read::default(),
        }
    }
}

/// The vocabulary entries the compilers read.
pub struct Attack {
    vocabulary: Option<std::sync::Arc<Vocabulary>>,
    vocabularies: Vocabularies,
}

impl Attack {
    /// The `att&ck` vocabulary of `vocabularies`.
    pub fn new(vocabularies: &Vocabularies) -> Self {
        Self {
            vocabulary: vocabularies.get(ATTACK),
            vocabularies: vocabularies.clone(),
        }
    }

    /// The entry `id` names: by key after the stage prefix
    /// is resolved, else the entry whose `legacy` is `id`.
    pub fn entry(&self, id: &str) -> Option<&Entry> {
        let vocabulary = self.vocabulary.as_deref()?;
        let key = self.vocabularies.identifier(ATTACK, id);
        if let Some(entry) = vocabulary.entries.get(key) {
            return Some(entry);
        }
        vocabulary.entries.values().find(|entry| {
            entry
                .extra
                .get("legacy")
                .and_then(|value| value.as_str())
                .is_some_and(|legacy| legacy == key)
        })
    }

    /// The entry's name.
    pub fn name(&self, id: &str) -> Option<&str> {
        self.entry(id).map(|entry| entry.name.as_str())
    }

    /// The entry's link, if it has one.
    pub fn link(&self, id: &str) -> Option<&str> {
        self.entry(id)
            .map(|entry| entry.link.as_str())
            .filter(|link| !link.is_empty())
    }

    /// The entry's stages (`tide.vocab.stages`).
    pub fn stages(&self, id: &str) -> Vec<String> {
        self.entry(id)
            .map(|entry| entry.stages.clone())
            .unwrap_or_default()
    }
}

/// The Enterprise ATT&CK tactics, in matrix order, with their ids.
pub const TACTIC_ORDER: [(&str, &str); 15] = [
    ("Reconnaissance", "TA0043"),
    ("Resource Development", "TA0042"),
    ("Initial Access", "TA0001"),
    ("Execution", "TA0002"),
    ("Persistence", "TA0003"),
    ("Privilege Escalation", "TA0004"),
    ("Stealth", "TA0005"),
    ("Defense Impairment", "TA0112"),
    ("Credential Access", "TA0006"),
    ("Discovery", "TA0007"),
    ("Lateral Movement", "TA0008"),
    ("Collection", "TA0009"),
    ("Command and Control", "TA0011"),
    ("Exfiltration", "TA0010"),
    ("Impact", "TA0040"),
];

/// The tactic a vocabulary stage maps to: its name in any case,
/// the misspelt `priviledge escalation`, and `defense evasion` as `Stealth`.
pub fn tactic(stage: &str) -> Option<(&'static str, &'static str)> {
    let key = stage.trim().to_lowercase();
    match key.as_str() {
        "priviledge escalation" => Some(("Privilege Escalation", "TA0004")),
        "defense evasion" => Some(("Stealth", "TA0005")),
        _ => TACTIC_ORDER
            .iter()
            .find(|(name, _)| name.to_lowercase() == key)
            .copied(),
    }
}

/// Name prefixes of the matrices other than Enterprise.
pub const NON_ENTERPRISE_PREFIXES: [&str; 2] = ["Mobile : ", "Industrial : "];

/// Whether a technique's name places it outside Enterprise ATT&CK.
pub fn non_enterprise(name: &str) -> bool {
    NON_ENTERPRISE_PREFIXES
        .iter()
        .any(|prefix| name.starts_with(prefix))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stages_map_to_tactics() {
        assert_eq!(tactic("execution"), Some(("Execution", "TA0002")));
        assert_eq!(tactic(" Defense Evasion "), Some(("Stealth", "TA0005")));
        assert_eq!(
            tactic("Priviledge Escalation"),
            Some(("Privilege Escalation", "TA0004"))
        );
        assert_eq!(tactic("Inhibit Response Function"), None);
    }

    #[test]
    fn bundled_entries_have_names_and_stages() {
        let attack = Attack::new(&Vocabularies::bundled());
        assert_eq!(
            attack.name("T1059"),
            Some("Command and Scripting Interpreter")
        );
        assert!(
            attack
                .stages("T1059")
                .iter()
                .any(|stage| stage == "Execution")
        );
        assert!(attack.entry("T0000000").is_none());
    }

    /// An index of `(family, uuid, document)`, laid over the way a load lays objects (so that the
    /// folded lookup a reference in another case resolves by is filled).
    fn index_of(objects: &[(&str, &str, &str)]) -> Index {
        let mut index = Index::default();
        for (family, uuid, text) in objects {
            index.objects.entry((*family).to_owned()).or_default();
            index.overlay(
                family,
                uuid,
                std::path::PathBuf::from(format!("{uuid}.yaml")),
                std::sync::Arc::new(opentide_schema::node::load(text).unwrap()),
            );
        }
        index
    }

    fn threat(uuid: &str, techniques: &str) -> (String, String, String) {
        (
            "threat".to_owned(),
            uuid.to_owned(),
            format!("metadata: {{uuid: {uuid}}}\nthreat: {{mitre_attack: [{techniques}]}}\n"),
        )
    }

    fn objective(uuid: &str, threats: &str) -> (String, String, String) {
        (
            "objective".to_owned(),
            uuid.to_owned(),
            format!("metadata: {{uuid: {uuid}}}\nobjective: {{threats: [{threats}]}}\n"),
        )
    }

    fn index_from(objects: &[(String, String, String)]) -> Index {
        let borrowed: Vec<(&str, &str, &str)> = objects
            .iter()
            .map(|(family, uuid, text)| (family.as_str(), uuid.as_str(), text.as_str()))
            .collect();
        index_of(&borrowed)
    }

    /// A signal is found after every object of every family: with two
    /// signals, the second resolves through its own owner, not the first's or
    /// an object's.
    #[test]
    fn a_signal_resolves_through_its_own_owner() {
        let mut index = index_from(&[
            objective("o1", "t1"),
            objective("o2", "t2"),
            threat("t1", "T1059"),
            threat("t2", "T1003"),
        ]);
        for (uuid, owner) in [("s0", "o2"), ("s1", "o1")] {
            index.signals.insert(
                uuid.to_owned(),
                opentide_workspace::index::Signal {
                    uuid: uuid.to_owned(),
                    owner: owner.to_owned(),
                    node: opentide_schema::node::load("{}\n")
                        .unwrap()
                        .root_ref()
                        .unwrap(),
                    owner_node: opentide_schema::node::load("{}\n")
                        .unwrap()
                        .root_ref()
                        .unwrap(),
                },
            );
        }
        assert_eq!(techniques(&index, "s0").unwrap(), ["T1003"]);
        assert_eq!(techniques(&index, "s1").unwrap(), ["T1059"]);
    }

    /// A reference names its object in any case (RFC 0011, #4071): the techniques of a
    /// detection model written `O1`, through an objective that lists `T1`, are those of the
    /// objective `o1` and the threat `t1`.
    #[test]
    fn a_reference_in_another_case_walks_to_its_object() {
        let index = index_from(&[
            objective("o1", "T1"),
            threat("t1", "T1059"),
            objective("o2", "gone"),
        ]);
        assert_eq!(techniques(&index, "O1").unwrap(), ["T1059"]);
        assert_eq!(techniques(&index, "o1").unwrap(), ["T1059"]);
        assert_eq!(techniques(&index, "T1").unwrap(), ["T1059"]);
        assert!(techniques(&index, "O2").unwrap().is_empty());
    }

    /// #2593: an objective whose `threats` lists itself twice is entered
    /// once, not 2^65 times. The walk runs on its own thread, so the old
    /// one fails here after ten seconds instead of running for ever.
    #[test]
    fn an_object_linked_twice_is_entered_once() {
        let (sender, receiver) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let index = index_from(&[
                objective("o1", "o1, o1, t1, o2"),
                objective("o2", "o2, o2, o1, t2"),
                threat("t1", "T1059"),
                threat("t2", "T1003"),
            ]);
            let _ = sender.send(techniques(&index, "o1"));
        });
        let resolved = receiver
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("the walk finishes");
        assert_eq!(resolved.unwrap(), ["T1059", "T1003"]);
    }

    /// #2653: a chain of links longer than the old depth limit of 64
    /// still reaches the techniques at its end.
    #[test]
    fn a_long_chain_of_links_reaches_its_techniques() {
        let mut objects: Vec<(String, String, String)> = (0..200)
            .map(|at| objective(&format!("o{at}"), &format!("o{}", at + 1)))
            .collect();
        objects.push(objective("o200", "t1"));
        objects.push(threat("t1", "T1059"));
        let index = index_from(&objects);
        assert_eq!(techniques(&index, "o0").unwrap(), ["T1059"]);
    }

    /// Objects `0 -> 1 -> 0` with techniques `T0` and `T1`.
    struct Two;

    impl Objects for Two {
        fn read(&self, at: usize, _log: Tracked<&mut Seq<usize>>) -> Read {
            Read {
                techniques: vec![format!("T{at}")],
                links: vec![1 - at],
                missing: None,
            }
        }
    }

    /// A walk costs what it reads, not the count of objects: `generate`
    /// walks from every object, so a cost in the count was quadratic. The
    /// old walk allocated a mark for each of the 2^40 objects here.
    #[test]
    fn a_walk_costs_what_it_reads() {
        assert_eq!(walk(&Two, 1 << 40, 0).unwrap(), ["T0", "T1"]);
    }

    /// Objects reached twice without a cycle give what they did when each
    /// link was walked: their techniques in first-seen order, once.
    #[test]
    fn shared_links_keep_the_first_seen_order() {
        let index = index_from(&[
            objective("o1", "o2, o3, t2"),
            objective("o2", "t1, t2"),
            objective("o3", "t2, t1, t3, o2"),
            threat("t1", "T1"),
            threat("t2", "T2, T1"),
            threat("t3", "T3"),
        ]);
        assert_eq!(techniques(&index, "o1").unwrap(), ["T1", "T2", "T3"]);
        assert_eq!(techniques(&index, "o3").unwrap(), ["T2", "T1", "T3"]);
    }
}
