//! The plain tree of a search, made from the parser's: every part with where
//! the search writes it, its parentheses gone and its macros expanded. Beside
//! it, the connectives and stages that the module is then held to, told from
//! the parser's tree alone.

use std::collections::BTreeSet;

use opentide_core::datasets::glob_matches;
use vstd::prelude::*;

use opentide_core::ByteSpan;
use opentide_core::splunk_macros::Expanded;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trim_end;
use opentide_spl::SyntaxKind as K;
use opentide_spl::SyntaxNode as Node;

#[cfg(verus_keep_ghost)]
use super::joined_said::{
    Back, list_joined, listed_under, lists, may_list, renamed_back, written_under,
};
#[cfg(verus_keep_ghost)]
use super::meaning::On;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{self, unslashed};
#[cfg(verus_keep_ghost)]
use super::meaning::terms;
#[cfg(verus_keep_ghost)]
use super::meaning::values::operators::holds;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{self, Made};
use super::place::Places;
use super::plain::{
    Aggregation, Among, Asked, Asks, Assigned, At, Called, Columns, Compare, Counts, Cut, Dedup,
    Directive, Does, Expr, Given, Inputlookup, Item, Join, Lookup, Makemv, Opt, Pipeline, Read,
    Reads, Says, Search, Sign, Sort, SortKey, Source, Stage, Tested, Tstats, When, Word, WordKind,
    Writes,
};
#[cfg(verus_keep_ghost)]
use super::spelled;
use super::time::{characters, lowered};
use super::whole::Seen;
use super::words::piece;
use crate::seal::Connective;
#[cfg(verus_keep_ghost)]
use crate::words::Case;

/// Bytes of the text that was read.
type Range = (usize, usize);

verus! {

/// Whether a token is a `NOT`.
spec fn negates(k: K) -> bool {
    k is NOT_KW || k is NOT_LOWER_KW || k is BANG
}

/// Whether a token is an `AND`.
spec fn conjoins(k: K) -> bool {
    k is AND_KW || k is AND_LOWER_KW
}

/// Whether a token is an `OR` or an `XOR`.
spec fn disjoins(k: K) -> bool {
    k is OR_KW || k is OR_LOWER_KW || k is XOR_KW
}

/// The join of an operator of arithmetic: every other token is `%`.
spec fn joined_by_sign(k: K) -> Join {
    match k {
        K::PLUS => Join::Plus,
        K::MINUS => Join::Minus,
        K::DOT => Join::Point,
        K::STAR => Join::Times,
        K::SLASH => Join::Over,
        _ => Join::Modulo,
    }
}

/// From the start of the first part to the end of the last.
spec fn spanned(parts: Seq<(Expr, Range)>) -> Range {
    if parts.len() == 0 {
        (0, 0)
    } else {
        (parts[0].1.0, parts.last().1.1)
    }
}

/// What a part adds to an `AND`, or to an `OR`: the members of one of the same
/// connective, and any other expression itself.
spec fn members(of: Expr, and: bool) -> Seq<Expr> {
    match of.says {
        Says::All(more) if and => more@,
        Says::Any(more) if !and => more@,
        _ => seq![of],
    }
}

/// The members of all the parts, in order.
spec fn flat(parts: Seq<(Expr, Range)>, and: bool) -> Seq<Expr>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else {
        flat(parts.drop_last(), and) + members(parts.last().0, and)
    }
}

/// The meaning of an expression.
#[verifier::opaque]
spec fn made_of(on: On, of: Expr) -> Made {
    values::made(on, of)
}

/// Whether all expressions hold, or any of them.
spec fn some_hold(on: On, of: Seq<Expr>, and: bool) -> bool {
    if and {
        forall|i: int| 0 <= i < of.len() ==> holds(made_of(on, #[trigger] of[i]))
    } else {
        exists|i: int| 0 <= i < of.len() && holds(made_of(on, #[trigger] of[i]))
    }
}

/// Whether all parts hold, or any of them.
spec fn together(on: On, parts: Seq<(Expr, Range)>, and: bool) -> bool {
    if and {
        forall|i: int| 0 <= i < parts.len() ==> holds(made_of(on, (#[trigger] parts[i]).0))
    } else {
        exists|i: int| 0 <= i < parts.len() && holds(made_of(on, (#[trigger] parts[i]).0))
    }
}

/// The parts read from the left, as far as the part `n`: `XOR` takes all that
/// stands before it, and every other join is `OR`.
spec fn read_left(on: On, joins: Seq<K>, parts: Seq<(Expr, Range)>, n: int) -> bool
    decreases n,
{
    if n <= 0 {
        holds(made_of(on, parts[0].0))
    } else if joins[n - 1] is XOR_KW {
        read_left(on, joins, parts, n - 1) != holds(made_of(on, parts[n].0))
    } else {
        read_left(on, joins, parts, n - 1) || holds(made_of(on, parts[n].0))
    }
}

/// Whether every part adds a member, as every expression that is read does: an
/// `AND` and an `OR` are never empty.
spec fn full(parts: Seq<(Expr, Range)>, and: bool) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> members((#[trigger] parts[i]).0, and).len() > 0
}

/// What the meaning says of a connective.
#[verifier::spinoff_prover]
proof fn lemma_connective(on: On, of: Expr)
    ensures
        of.says matches Says::All(p) ==> holds(made_of(on, of)) == some_hold(on, p@, true),
        of.says matches Says::Any(p) ==> holds(made_of(on, of)) == some_hold(on, p@, false),
        of.says matches Says::Xor(a, b) ==> holds(made_of(on, of)) == (holds(made_of(on, *a))
            != holds(made_of(on, *b))),
{
    reveal(made_of);
}

proof fn lemma_flat_full(parts: Seq<(Expr, Range)>, and: bool)
    requires
        full(parts, and),
    ensures
        flat(parts, and).len() >= parts.len(),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let before = parts.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies members(
            (#[trigger] before[i]).0,
            and,
        ).len() > 0 by {
            assert(before[i] == parts[i]);
        }
        lemma_flat_full(before, and);
        assert(parts.last() == parts[parts.len() - 1]);
    }
}

proof fn lemma_one_more(on: On, parts: Seq<(Expr, Range)>, one: (Expr, Range))
    ensures
        together(on, parts.push(one), false) == (together(on, parts, false) || holds(
            made_of(on, one.0),
        )),
{
    let all = parts.push(one);
    if together(on, parts, false) {
        let i = choose|i: int| 0 <= i < parts.len() && holds(made_of(on, (#[trigger] parts[i]).0));
        assert(all[i] == parts[i]);
    }
    if holds(made_of(on, one.0)) {
        assert(all[parts.len() as int] == one);
    }
    if together(on, all, false) {
        let i = choose|i: int| 0 <= i < all.len() && holds(made_of(on, (#[trigger] all[i]).0));
        if i < parts.len() {
            assert(all[i] == parts[i]);
        }
    }
}

proof fn lemma_flat_holds(on: On, parts: Seq<(Expr, Range)>, and: bool)
    ensures
        some_hold(on, flat(parts, and), and) == together(on, parts, and),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let (before, one) = (parts.drop_last(), parts.last().0);
        lemma_flat_holds(on, before, and);
        let (a, b) = (flat(before, and), members(one, and));
        assert(flat(parts, and) == a + b);
        assert(some_hold(on, b, and) == holds(made_of(on, one))) by {
            lemma_connective(on, one);
            if b == seq![one] {
                assert(b[0] == one);
            }
        }
        assert(some_hold(on, a + b, and) == if and {
            some_hold(on, a, and) && some_hold(on, b, and)
        } else {
            some_hold(on, a, and) || some_hold(on, b, and)
        }) by {
            assert forall|i: int| 0 <= i < a.len() implies (a + b)[i] == #[trigger] a[i] by {}
            assert forall|i: int| 0 <= i < b.len() implies (a + b)[a.len() + i]
                == #[trigger] b[i] by {}
            assert forall|i: int| 0 <= i < (a + b).len() implies #[trigger] (a + b)[i] == if i
                < a.len() {
                a[i]
            } else {
                b[i - a.len()]
            } by {}
        }
        assert(together(on, parts, and) == if and {
            together(on, before, and) && holds(made_of(on, one))
        } else {
            together(on, before, and) || holds(made_of(on, one))
        }) by {
            assert(parts =~= before.push(parts.last()));
            if and {
                lemma_one_more_and(on, before, parts.last());
            } else {
                lemma_one_more(on, before, parts.last());
            }
        }
    }
}

proof fn lemma_one_more_and(on: On, parts: Seq<(Expr, Range)>, one: (Expr, Range))
    ensures
        together(on, parts.push(one), true) == (together(on, parts, true) && holds(
            made_of(on, one.0),
        )),
{
    let all = parts.push(one);
    if together(on, all, true) {
        assert(all[parts.len() as int] == one);
        assert forall|i: int| 0 <= i < parts.len() implies holds(
            made_of(on, (#[trigger] parts[i]).0),
        ) by {
            assert(all[i] == parts[i]);
        }
    }
    if together(on, parts, true) && holds(made_of(on, one.0)) {
        assert forall|i: int| 0 <= i < all.len() implies holds(
            made_of(on, (#[trigger] all[i]).0),
        ) by {
            if i < parts.len() {
                assert(all[i] == parts[i]);
            }
        }
    }
}

} // verus!

/// The plain tree of a parsed search; none where it has no stage. `expanded`
/// is what its macros gave, where the tree is of that text.
// unproved(library): it walks the parser's tree
pub(super) fn query(tree: &Node, expanded: Option<&Expanded>) -> Option<Pipeline> {
    let first = tree.children().find(|n| n.children().next().is_some())?;
    Some(pipeline(&first, &Places(expanded)))
}

#[verus_spec(r =>
    ensures
        places.0 is None ==> r.span.start == range.0 && r.span.end == range.1 && r.via@.len() == 0,
)]
fn at_of(places: &Places<'_>, range: Range) -> At {
    At {
        span: places.span(range),
        via: places.via(range),
    }
}

fn place(places: &Places<'_>, of: &Node) -> At {
    at_of(places, range(of))
}

// unproved(library): it walks the parser's tree
fn pipeline(of: &Node, places: &Places<'_>) -> Pipeline {
    let all = of.children().enumerate();
    let mut stages: Vec<Stage> = Vec::new();
    for (i, one) in all {
        let mut one = stage(&one, i == 0, places);
        if let Does::Makemv(makemv) = &mut one.does {
            let field = makemv.field.as_deref();
            makemv.joined = field.is_some_and(|name| joined_before(&stages, name));
        }
        stages.push(one);
    }
    Pipeline { stages }
}

/// Whether `name` may hold, after these stages, a list that one of them put together with
/// something else than a line feed, which is how a list of the events, of `eval`, of `rex` and of
/// `spath` is put together: `values` and `list` join by a blank or by `delim=`, `makemv` by its
/// delimiter. The stages are read backwards, the name as it was called before each `rename`.
#[verus_spec(r =>
    ensures
        r == list_joined(stages@, stages@.len() as int, name@),
    decreases stages@,
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn joined_before(stages: &[Stage], name: &str) -> bool {
    let mut name = name.to_owned();
    proof_decl! { let ghost asked = name@; }
    let mut n = stages.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= stages@.len(),
            list_joined(stages@, stages@.len() as int, asked) == list_joined(stages@, n as int, name@),
        decreases n,
    ))]
    while n > 0 {
        n -= 1;
        let stage = &stages[n];
        proof! {
            reveal_with_fuel(list_joined, 2);
        }
        match &stage.does {
            Does::Counts(counts) => {
                if lists_into(&counts.items, &name) {
                    return true;
                }
                // `stats` and `chart` keep nothing else that they do not make: a field after
                // `by` has one value in each row.
                let command = stage.name.as_str();
                if command == "stats" || command == "chart" {
                    return false;
                }
            }
            Does::Tstats(tstats) => return lists_into(&tstats.items, &name),
            Does::Makemv(makemv) =>
            {
                #[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
                if let Some(field) = &makemv.field {
                    if field.as_str() == name.as_str() {
                        return true;
                    }
                }
            }
            Does::Rename(Some(pairs)) => {
                if let Some(found) = renamed_from(pairs, &mut name) {
                    return found;
                }
            }
            Does::Eval(Some(parts)) => {
                if is_set(parts, &name) {
                    return false;
                }
            }
            Does::Mvexpand(Some(field)) | Does::Nomv(Some(field)) => {
                if field.as_str() == name.as_str() {
                    return false;
                }
            }
            Does::Append(Some(sub)) | Does::Join(Some(sub), ..) => {
                if joined_before(&sub.stages, &name) {
                    return true;
                }
            }
            Does::Multisearch(Some(parts)) => {
                let mut k = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= parts@.len(),
                        n < stages@.len(),
                        stage == stages@[n as int],
                        stage.does matches Does::Multisearch(Some(l)) && l == *parts,
                        forall|i: int| 0 <= i < k ==> !(#[trigger] parts@[i] matches Some(sub)
                            && list_joined(sub.stages@, sub.stages@.len() as int, name@)),
                    decreases parts@.len() - k,
                ))]
                while k < parts.len() {
                    #[expect(
                        clippy::collapsible_if,
                        reason = "Verus takes no `let` in a condition"
                    )]
                    if let Some(sub) = &parts[k] {
                        if joined_before(&sub.stages, &name) {
                            return true;
                        }
                    }
                    k += 1;
                }
            }
            // Of these only the words are read.
            Does::Unread => {
                let command = stage.name.as_str();
                if command == "transaction" {
                    return true;
                }
                if command == "mvcombine" && is_given(&stage.given, &name) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// A name followed backwards through a `rename`: what it answers, or none where the name, as
/// it is then called, is to be followed on.
#[verus_spec(r =>
    ensures
        match renamed_back(pairs@, pairs@.len() as int, old(name)@) {
            Back::Listed => r == Some(true),
            Back::Not => r == Some(false),
            Back::Before(before) => r is None && final(name)@ == before,
        },
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn renamed_from(pairs: &[(String, String)], name: &mut String) -> Option<bool> {
    proof_decl! { let ghost after = name@; }
    let mut k = pairs.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= pairs@.len(),
            renamed_back(pairs@, pairs@.len() as int, after)
                == renamed_back(pairs@, k as int, name@),
        decreases k,
    ))]
    while k > 0 {
        k -= 1;
        let (old, new) = &pairs[k];
        if has_star(new) {
            // Which field is moved there is not worked out.
            if glob_matches(new, name) {
                return Some(true);
            }
        } else if new.as_str() == name.as_str() {
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(clippy::assigning_clones, reason = "`clone_from` has no contract")
            )]
            {
                *name = old.clone();
            }
        } else if old.as_str() == name.as_str() {
            return Some(false);
        }
    }
    None
}

/// Whether one of these sets the field.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < parts@.len() && (#[trigger] parts@[i]).name@ == name@,
)]
fn is_set(parts: &[Assigned], name: &str) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= parts@.len(),
            forall|i: int| 0 <= i < k ==> (#[trigger] parts@[i]).name@ != name@,
        decreases parts@.len() - k,
    ))]
    while k < parts.len() {
        if parts[k].name.as_str() == name {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether the field is one of the words a stage is given.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < given@.len() && (#[trigger] given@[i]).1@ == name@,
)]
fn is_given(given: &[(Option<String>, String)], name: &str) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= given@.len(),
            forall|i: int| 0 <= i < k ==> (#[trigger] given@[i]).1@ != name@,
        decreases given@.len() - k,
    ))]
    while k < given.len() {
        if given[k].1.as_str() == name {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether a text has a `*`.
#[verus_spec(r => ensures r == of@.contains('*'))]
fn has_star(of: &str) -> bool {
    let all = characters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == of@,
            forall|k: int| 0 <= k < i ==> #[trigger] all@[k] != '*',
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == '*' {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a function, in any letter case, is `values` or `list`.
#[verus_spec(r => ensures r == lists(function@))]
fn is_listing(function: &str) -> bool {
    let all = characters(function);
    let small_ones = lowered(&all, 0, all.len());
    proof! { assert(all@.subrange(0, all@.len() as int) =~= all@); }
    let word = small_ones.as_str();
    word == "values" || word == "list"
}

/// Whether `values` or `list` of these items writes `name`, or may: one of a pattern with `*`
/// writes whatever it finds.
#[verus_spec(r => ensures r == listed_under(items@, name@))]
fn lists_into(items: &[Item], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            forall|k: int| 0 <= k < i ==> !may_list(#[trigger] items@[k], name@),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        if writes_into(&items[i], name) {
            return true;
        }
        i += 1;
    }
    false
}

/// [`lists_into`] of one item.
#[verus_spec(r => ensures r == may_list(*item, name@))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::single_char_add_str,
        reason = "a text is added, which has a contract"
    )
)]
fn writes_into(item: &Item, name: &str) -> bool {
    let Some(asks) = &item.asks else {
        // No shape of an aggregate, such as `values(*) as *`: it may write any field.
        return match &item.same {
            Some((function, _)) => is_listing(function),
            None => false,
        };
    };
    if !is_listing(&asks.function) {
        return false;
    }
    let of = match &asks.of {
        Some(Reads::Name(_, of)) => of.as_str(),
        Some(Reads::Call { text, .. }) => text.as_str(),
        _ => return true,
    };
    if has_star(of) {
        return true;
    }
    match &asks.alias {
        Some(alias) => alias.as_str() == name,
        None => {
            let mut made = asks.function.clone();
            made.push_str("(");
            made.push_str(of);
            made.push_str(")");
            proof! { assert(made@ =~= written_under(asks.function@, asks.alias, of@)); }
            made.as_str() == name
        }
    }
}

// unproved(library): it walks the parser's tree
fn stage(of: &Node, first: bool, places: &Places<'_>) -> Stage {
    let at = place(places, of);
    let name = command(of);
    let bare = |does| (Vec::new(), Vec::new(), does);
    let (given, options, does) = match of.kind() {
        K::BARE_SEARCH => bare(Does::Search(Some(terms(of, first, places)))),
        K::SEARCH_COMMAND => bare(Does::Search(
            child(of, K::SEARCH_EXPRESSION).map(|e| terms(&e, first, places)),
        )),
        K::MACRO_CALL => bare(Does::Macro(called(of))),
        // What the macro makes of the rest of the stage, only the tenant knows: the box of the
        // macro, given the whole stage as it is written.
        K::MACRO_STAGE => bare(Does::Macro(Called {
            name: child(of, K::MACRO_CALL).map_or_else(String::new, |m| called(&m).name),
            given: Some(text(of)),
        })),
        _ => {
            let by_words = is_listed(of.kind());
            let options = options(of).into_iter().map(|(name, option)| Opt {
                name,
                value: if by_words {
                    argument_name(&after_equals(&text(&option)))
                } else {
                    value(&option)
                },
                joins: joins(&option),
            });
            // Parts that are one word to Splunk say something else alone.
            let does = if by_words && cut_apart(of) {
                Does::Unread
            } else {
                does(&name, of, first, places)
            };
            (given(of), options.collect(), does)
        }
    };
    Stage {
        at,
        starts: u64::from(u32::from(of.text_range().start())),
        name,
        given,
        options,
        does,
    }
}

/// What a box of a stage is given: its words, or past a hundred of them its
/// whole text.
// unproved(library): it walks the parser's tree
fn given(of: &Node) -> Vec<(Option<String>, String)> {
    let list = child(of, K::ARGUMENT_LIST);
    let parts = nodes(list.as_ref().unwrap_or(of));
    if parts.len() > 100 {
        return vec![(None, text(of))];
    }
    parts
        .iter()
        .map(|part| {
            if matches!(
                part.kind(),
                K::COMMAND_OPTION | K::DEDUP_OPTION | K::TSTATS_OPTION
            ) {
                let written = text(part);
                let name = written.split('=').next().unwrap_or_default().trim();
                (Some(name.to_owned()), value(part))
            } else {
                (None, text(part))
            }
        })
        .collect()
}

/// What a command says, for each that the lowering reads.
// unproved(library): it walks the parser's tree
fn does(name: &str, of: &Node, first: bool, places: &Places<'_>) -> Does {
    match name {
        "where" => Does::Where(of.children().next().map(|e| expr(&e, places).0)),
        "eval" => Does::Eval(assigned(of, places)),
        "stats" | "chart" | "eventstats" | "streamstats" => Does::Counts(counts(of, places)),
        "top" | "rare" => Does::Top(words(of)),
        "tstats" => Does::Tstats(tstats(of, places)),
        "bin" | "bucket" | "discretize" => Does::Bin(words(of)),
        "table" | "fields" => Does::Columns(Columns {
            minus: has(of, K::MINUS),
            names: listed(of),
        }),
        "rename" => Does::Rename(nodes(of).iter().map(pair).collect()),
        "regex" => Does::Regex(tested(of)),
        "rex" | "erex" => Does::Rex(pattern(of)),
        "fillnull" => Does::Fill(listed(of)),
        "head" | "tail" => Does::Head(cut(of)),
        "sort" => Does::Sort(sort(of)),
        "dedup" => Does::Dedup(dedup(of)),
        "makemv" => Does::Makemv(makemv(of)),
        "nomv" => Does::Nomv(arguments(of).first().map(self::name)),
        "mvexpand" => Does::Mvexpand(
            words_of(of)
                .iter()
                .find(|w| is_name(w))
                .and_then(|w| field(w)),
        ),
        "append" => Does::Append(appended(of, places)),
        "join" => Does::Join(appended(of, places), joined(of), join_names(of)),
        "multisearch" => Does::Multisearch(searches(of, places)),
        "lookup" => Does::Lookup(lookup(of)),
        "inputlookup" if first => Does::Inputlookup(inputlookup(of, places)),
        "makeresults" => Does::Makeresults(!arguments(of).is_empty()),
        "strcat" => Does::Strcat(words(of)),
        "convert" => Does::Convert(words(of)),
        "outputlookup" | "outputcsv" | "collect" | "summaryindex" | "sumindex" | "stash"
        | "sendemail" => Does::Writes(Writes {
            joins: joins(of),
            table: first_name(of).map(|n| self::name(&n)),
            argument: arguments(of).first().map(self::name),
        }),
        "spath" => Does::Spath(first_name(of).map(|n| self::name(&n))),
        _ => Does::Unread,
    }
}

// ---- The terms of a search ----

/// The terms of a search, and apart from them those that set its window where
/// it `generates` its rows.
// unproved(library): it walks the parser's tree
fn terms(of: &Node, generates: bool, places: &Places<'_>) -> Search {
    let (cond, times) = search(of, generates);
    let times = times.iter().filter_map(|time| {
        let (word, value) = when(time)?;
        Some(When {
            at: place(places, time),
            word,
            value,
        })
    });
    Search {
        terms: cond.map(|c| asked(&c, places)),
        times: times.collect(),
    }
}

// unproved(library): it walks the parser's tree
fn asked(of: &Cond, places: &Places<'_>) -> Asked {
    let at = at_of(places, of.range());
    let all = |of: &[Cond]| of.iter().map(|c| asked(c, places)).collect();
    let asks = match of {
        Cond::All(of) => Asks::All(all(of)),
        Cond::Any(of) => Asks::Any(all(of)),
        Cond::Not(one, _) => Asks::Not(Box::new(asked(one, places))),
        // A search has no `XOR`.
        Cond::Xor(..) => Asks::Unread(String::new()),
        Cond::One(node) => asks(node, places),
    };
    Asked { at, asks }
}

/// One term.
// unproved(library): it walks the parser's tree
fn asks(of: &Node, places: &Places<'_>) -> Asks {
    match of.kind() {
        K::FIELD_VALUE => Asks::Compare(compare(of)),
        K::IN_CLAUSE => Asks::Among(among(of, places)),
        K::MACRO_CALL => Asks::Macro(called(of)),
        K::SUBSEARCH => Asks::Rows(
            child(of, K::PIPELINE).map(|p| pipeline(&p, places)),
            text(of),
        ),
        K::TERM_CLAUSE | K::CASE_CLAUSE => Asks::Directive(directive(of)),
        _ if glued(of) => Asks::Unread(text(of)),
        _ => Asks::Word(text(of)),
    }
}

/// Whether a word is a string and what is glued to it, `"f"()`: Splunk takes it,
/// and what it finds is not known here.
// unproved(library): it walks the parser's tree
fn glued(word: &Node) -> bool {
    word.kind() == K::SEARCH_WORD
        && word
            .children_with_tokens()
            .any(|e| e.kind() == K::STRING_TOKEN)
}

// unproved(library): it walks the parser's tree
fn compare(of: &Node) -> Compare {
    let sign = match tokens(of).first() {
        Some(K::EQ) => Some(Sign::Eq),
        Some(K::NE) => Some(Sign::Ne),
        Some(K::LT) => Some(Sign::Lt),
        Some(K::LE) => Some(Sign::Le),
        Some(K::GT) => Some(Sign::Gt),
        Some(K::GE) => Some(Sign::Ge),
        _ => None,
    };
    let value = child(of, K::FIELD_VALUE_RHS).and_then(|written| {
        let inner = written.children().next()?;
        Some(match inner.kind() {
            K::TERM_CLAUSE | K::CASE_CLAUSE | K::SUBSEARCH => Given::Unread(text(&written)),
            K::MACRO_CALL => Given::Macro(called(&inner)),
            K::VALUE_LIST => Given::List,
            _ if glued(&inner) => Given::Unread(text(&written)),
            _ => Given::Written(text(&written)),
        })
    });
    Compare {
        text: text(of),
        field: child(of, K::FIELD_REF).map(|f| name(&f)),
        sign,
        value,
        is_time: when(of).is_some(),
    }
}

/// `field IN (a, b*)`.
// unproved(library): it walks the parser's tree
fn among(of: &Node, places: &Places<'_>) -> Among {
    let values = child(of, K::VALUE_LIST).map(|list| {
        let values = list.children().map(|one| {
            let given = match one.kind() {
                K::MACRO_CALL => Given::Macro(called(&one)),
                K::TERM_CLAUSE | K::CASE_CLAUSE | K::SUBSEARCH => Given::Unread(text(&one)),
                _ if glued(&one) => Given::Unread(text(&one)),
                _ => Given::Written(text(&one)),
            };
            (given, place(places, &one))
        });
        values.collect()
    });
    Among {
        text: text(of),
        field: child(of, K::FIELD_REF).map(|f| name(&f)),
        values,
    }
}

/// `TERM(x)` and `CASE(x)`.
// unproved(library): it walks the parser's tree
fn directive(of: &Node) -> Directive {
    let mut parts = of.children();
    let inside = match parts.next() {
        None => Some(String::new()),
        Some(first) => {
            let comment = first.children_with_tokens().any(|e| e.kind() == K::COMMENT);
            let plain = parts.next().is_none() && first.kind() == K::TERM_TEXT && !comment;
            plain.then(|| text(&first))
        }
    };
    Directive {
        is_term: of.kind() == K::TERM_CLAUSE,
        text: text(of),
        inside,
    }
}

fn called(of: &Node) -> Called {
    call(&text(of))
}

/// A macro's call: its name between the backticks, and what it is given.
#[verus_spec(r =>
    ensures
        r.name@ == spelled::called_as(written@).0,
        match r.given {
            Some(given) => spelled::called_as(written@).1 == Some(given@),
            None => spelled::called_as(written@).1 is None,
        },
)]
fn call(written: &str) -> Called {
    let s = characters(written);
    let mut from = 0;
    proof! { assert(s@.skip(0) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= s@.len(),
            spelled::behind_ticks(s@.skip(from as int)) == spelled::behind_ticks(s@),
        decreases s@.len() - from,
    ))]
    while from < s.len() && s[from] == '`' {
        proof! { assert(s@.skip(from as int).skip(1) =~= s@.skip(from + 1)); }
        from += 1;
    }
    let mut to = s.len();
    proof! { assert(s@.subrange(from as int, to as int) =~= s@.skip(from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to <= s@.len(),
            spelled::before_ticks(s@.subrange(from as int, to as int))
                == spelled::before_ticks(spelled::behind_ticks(s@)),
        decreases to,
    ))]
    while to > from && s[to - 1] == '`' {
        proof! { assert(s@.subrange(from as int, to as int).drop_last() =~= s@.subrange(from as int, to - 1)); }
        to -= 1;
    }
    let paren = place_of(&s, from, to, '(');
    let front = piece(s.as_slice(), from, paren);
    let name = front.as_str().trim().to_owned();
    proof_decl! { let ghost inside = s@.subrange(from as int, to as int); }
    proof! {
        assert(inside =~= spelled::before_ticks(spelled::behind_ticks(s@)));
        assert(front@ =~= inside.take(paren - from));
    }
    let given = if paren < to {
        let mut end = to;
        proof! {
            assert(inside.skip(paren - from + 1) =~= s@.subrange(paren + 1, to as int));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                paren < end <= to <= s@.len(),
                trim_end(s@.subrange(paren + 1, end as int)) == trim_end(s@.subrange(paren + 1, to as int)),
            decreases end,
        ))]
        while end > paren + 1 && s[end - 1].is_whitespace() {
            proof! { assert(s@.subrange(paren + 1, end as int).drop_last() =~= s@.subrange(paren + 1, end - 1)); }
            end -= 1;
        }
        proof! { assert(trim_end(s@.subrange(paren + 1, end as int)) == s@.subrange(paren + 1, end as int)); }
        if end > paren + 1 && s[end - 1] == ')' {
            proof! { assert(s@.subrange(paren + 1, end as int).drop_last() =~= s@.subrange(paren + 1, end - 1)); }
            end -= 1;
        }
        Some(piece(s.as_slice(), paren + 1, end))
    } else {
        None
    };
    Called { name, given }
}

/// Where a character first stands between two places, and else the second.
#[verus_spec(r =>
    requires
        from <= to <= s@.len(),
    ensures
        from <= r <= to,
        r == from + spelled::first_of(s@.subrange(from as int, to as int), c),
)]
fn place_of(s: &[char], from: usize, to: usize, c: char) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= s@.len(),
            from + spelled::first_of(s@.subrange(from as int, to as int), c)
                == i + spelled::first_of(s@.subrange(i as int, to as int), c),
        decreases to - i,
    ))]
    while i < to && s[i] != c {
        proof! { assert(s@.subrange(i as int, to as int).skip(1) =~= s@.subrange(i + 1, to as int)); }
        i += 1;
    }
    i
}

// ---- The expressions of `eval` and `where` ----

/// An expression, and the bytes of the condition it is: what `at` says, before
/// the places are resolved.
// unproved(library): it walks the parser's tree
fn expr(of: &Node, places: &Places<'_>) -> (Expr, Range) {
    let whole = range(of);
    let mut node = of.clone();
    while node.kind() == K::PAREN_EXPR {
        let Some(inner) = node.children().next() else {
            break;
        };
        node = inner;
    }
    let (says, at) = says(&node, places);
    let expr = Expr {
        at: at_of(places, at),
        outer: at_of(places, whole),
        read: whole,
        says,
    };
    (expr, at)
}

/// What a node without parentheses around it says, and the bytes of the
/// condition it is.
// unproved(library): it walks the parser's tree
fn says(of: &Node, places: &Places<'_>) -> (Says, Range) {
    let here = range(of);
    let says = match of.kind() {
        K::IDENTIFIER | K::BOOLEAN => Says::Name(text(of)),
        K::NUMBER => Says::Number(text(of)),
        K::STR => {
            let written = text(of);
            match quoted(&written) {
                Some((inside, '\'')) => Says::Field(inside.to_owned()),
                Some((inside, _)) => Says::Text(unescaped(inside)),
                None => Says::Text(written),
            }
        }
        K::UNARY_EXPR => unary(of, places),
        K::BIN_EXPR => return binary(of, places),
        K::FUNCTION_CALL => match of.children().next() {
            Some(name) => {
                let given = of.children().skip(1);
                Says::Call(word(&name), given.map(|a| expr(&a, places).0).collect())
            }
            None => unread(of),
        },
        K::MACRO_CALL => Says::Macro(called(of)),
        _ => unread(of),
    };
    (says, here)
}

/// A node that no module says: what its box is called, and what it reads.
fn unread(of: &Node) -> Says {
    Says::Unread(command(of), reads(of))
}

/// The names and literals of a node, in order. A function's own name is none.
// unproved(library): it walks the parser's tree
fn reads(of: &Node) -> Vec<Read> {
    let mut found = Vec::new();
    for node in of.descendants() {
        let called = node.parent().is_some_and(|p| {
            p.kind() == K::FUNCTION_CALL && p.children().next().as_ref() == Some(&node)
        });
        match node.kind() {
            K::IDENTIFIER if !called => found.push(Read::Name(text(&node))),
            K::STR => found.push(match quoted(&text(&node)) {
                Some((inside, '\'')) => Read::Field(inside.to_owned()),
                _ => Read::Text(name(&node)),
            }),
            K::NUMBER => found.push(Read::Text(name(&node))),
            _ => {}
        }
    }
    found
}

// unproved(library): it walks the parser's tree
fn unary(of: &Node, places: &Places<'_>) -> Says {
    let Some(inner) = of.children().next() else {
        return unread(of);
    };
    let inner = || Box::new(expr(&inner, places).0);
    match tokens(of).first() {
        Some(K::MINUS) => Says::Minus(inner()),
        Some(K::PLUS) => Says::Plus(inner()),
        Some(&sign) if is_not(sign) => Says::Not(inner()),
        _ => unread(of),
    }
}

// unproved(library): it walks the parser's tree
fn binary(of: &Node, places: &Places<'_>) -> (Says, Range) {
    let here = range(of);
    let joins = tokens(of);
    let sides = nodes(of);
    let Some(first) = joins.first().copied() else {
        return (unread(of), here);
    };
    if sides.len() != joins.len() + 1 {
        return (unread(of), here);
    }
    let says = match first {
        K::AND_KW | K::AND_LOWER_KW | K::OR_KW | K::OR_LOWER_KW | K::XOR_KW => {
            let and = joins.iter().all(|k| is_and(*k));
            if and || joins.iter().all(|k| is_or(*k)) {
                // The sides are read before they are put together, so that
                // only small frames stand on the stack while the reader goes
                // down into them.
                let parts = each(&sides, places);
                return if and {
                    chain(parts, true)
                } else {
                    either(&joins, parts, places)
                };
            }
            unread(of)
        }
        K::PLUS | K::MINUS | K::DOT | K::STAR | K::SLASH | K::PERCENT => {
            operands(of, &joins, &sides, places)
        }
        _ => compared(of, first, &sides, places),
    };
    (says, here)
}

/// Operands with arithmetic operators, or points, between them.
// unproved(library): it walks the parser's tree
fn operands(of: &Node, joins: &[K], sides: &[Node], places: &Places<'_>) -> Says {
    let mut sides = sides.iter().map(|s| expr(s, places).0);
    match sides.next() {
        Some(one) => {
            let rest = joins.iter().map(|k| join(*k)).zip(sides);
            Says::Chain(Box::new(one), rest.collect())
        }
        None => unread(of),
    }
}

/// A comparison, `IN` or `LIKE`: `a < b < c` is an error in Splunk.
// unproved(library): it walks the parser's tree
fn compared(of: &Node, sign: K, sides: &[Node], places: &Places<'_>) -> Says {
    let [left, right] = sides else {
        return unread(of);
    };
    let one = |of: &Node| Box::new(expr(of, places).0);
    let (sign, written) = match sign {
        K::IN_KW | K::IN_LOWER_KW => {
            let tested = one(left);
            // It may name any values, and is no empty list.
            if right.kind() == K::MACRO_CALL {
                return Says::AmongMacro(tested, called(right));
            }
            let values = right.children().map(|v| expr(&v, places).0);
            return Says::Among(tested, values.collect());
        }
        K::LIKE_KW | K::LIKE_LOWER_KW => return Says::Like(one(left), one(right)),
        K::EQ => (Sign::Eq, "="),
        K::EQ2 => (Sign::Eq, "=="),
        K::NE => (Sign::Ne, "!="),
        K::LT_GT => (Sign::Ne, "<>"),
        K::LT => (Sign::Lt, "<"),
        K::LE => (Sign::Le, "<="),
        K::GT => (Sign::Gt, ">"),
        K::GE => (Sign::Ge, ">="),
        _ => return unread(of),
    };
    Says::Compare(sign, written.to_owned(), one(left), one(right))
}

/// The parts of an `AND`, or of an `OR`, with those of the same connective in
/// parentheses among them. One part alone is itself.
#[verus_spec(r =>
    ensures
        r.1 == spanned(parts@),
        flat(parts@, and).len() == 1 ==> r.0 == flat(parts@, and)[0].says,
        flat(parts@, and).len() != 1 && and ==> (r.0 matches Says::All(v)
            && v@ == flat(parts@, and)),
        flat(parts@, and).len() != 1 && !and ==> (r.0 matches Says::Any(v)
            && v@ == flat(parts@, and)),
        flat(parts@, and).len() != 1 ==> forall|on: On, e: Expr|
            e.says == r.0 ==> holds(#[trigger] made_of(on, e)) == together(on, parts@, and),
)]
fn chain(parts: Vec<(Expr, Range)>, and: bool) -> (Says, Range) {
    let n = parts.len();
    let from = if n == 0 { 0 } else { parts[0].1.0 };
    let to = if n == 0 { 0 } else { parts[n - 1].1.1 };
    let mut flat = Vec::new();
    proof_decl! { let ghost all = parts@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == all,
            flat@ == self::flat(all.take(it.index() as int), and),
    ))]
    for (one, _) in parts {
        proof! {
            assert(all.take(it.index() + 1).drop_last() =~= all.take(it.index() as int));
        }
        let Expr {
            at,
            outer,
            read,
            says,
        } = one;
        match says {
            Says::All(mut more) if and => flat.append(&mut more),
            Says::Any(mut more) if !and => flat.append(&mut more),
            says => flat.push(Expr {
                at,
                outer,
                read,
                says,
            }),
        }
    }
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert forall|on: On| #[trigger] some_hold(on, self::flat(all, and), and) == together(on, all, and) by {
            lemma_flat_holds(on, all, and);
        }
    }
    proof_decl! { let ghost flatten = flat@; }
    #[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
    if flat.len() == 1 {
        if let Some(one) = flat.pop() {
            return (one.says, (from, to));
        }
    }
    let says = if and {
        Says::All(flat)
    } else {
        Says::Any(flat)
    };
    proof! {
        assert forall|on: On, e: Expr| e.says == says implies holds(#[trigger] made_of(on, e)) == together(on, all, and) by {
            lemma_connective(on, e);
            assert(some_hold(on, flatten, and) == together(on, all, and));
        }
    }
    (says, (from, to))
}

/// Each side of a connective, read.
// unproved(library): it walks the parser's tree
fn each(sides: &[Node], places: &Places<'_>) -> Vec<(Expr, Range)> {
    let mut parts = Vec::with_capacity(sides.len());
    for side in sides {
        parts.push(expr(side, places));
    }
    parts
}

/// `a or b xor c`: each `XOR` takes all that stands before it.
#[verus_spec(r =>
    requires
        joins@.len() + 1 == parts@.len(),
        full(parts@, false),
    ensures
        r.1 == spanned(parts@),
        parts@.len() > 1 ==> forall|on: On, e: Expr|
            e.says == r.0 ==> holds(#[trigger] made_of(on, e)) == read_left(
                on,
                joins@,
                parts@,
                joins@.len() as int,
            ),
        parts@.len() == 1 ==> r.0 == parts@[0].0.says,
)]
#[expect(
    clippy::explicit_counter_loop,
    reason = "the prover takes no `enumerate`"
)]
fn either(joins: &[K], parts: Vec<(Expr, Range)>, places: &Places<'_>) -> (Says, Range) {
    let mut held: Vec<(Expr, Range)> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost all = parts@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == all,
            joins@.len() + 1 == all.len(),
            i == it.index(),
            i > 0 ==> held@.len() > 0 && spanned(held@) == spanned(all.take(i as int))
                && forall|on: On| #[trigger]
                    together(on, held@, false) == read_left(on, joins@, all, i - 1),
            i == 0 ==> held@.len() == 0,
            full(all, false),
            full(held@, false),
            i == 1 ==> held@ == seq![all[0]],
            i > 1 ==> held@.len() > 1 || held@[0].0.says is Xor,
    ))]
    for part in parts {
        proof_decl! { let ghost (was, now) = (held@, part); }
        proof! {
            assert(now == all[i as int]);
            assert(members(now.0, false).len() > 0);
        }
        if i > 0 && matches!(joins[i - 1], K::XOR_KW) {
            let mut taken = Vec::new();
            std::mem::swap(&mut taken, &mut held);
            let before = any_of(taken, places);
            let range = (before.1.0, part.1.1);
            proof_decl! { let ghost left = before.0; }
            let says = Says::Xor(Box::new(before.0), Box::new(part.0));
            let next = made(says, range, places);
            held.push((next, range));
            proof! {
                assert forall|on: On| #[trigger] together(on, held@, false) == read_left(on, joins@, all, i as int) by {
                    lemma_connective(on, held@[0].0);
                    assert(holds(made_of(on, left)) == together(on, was, false));
                    assert(holds(made_of(on, held@[0].0)) == (holds(made_of(on, left)) != holds(made_of(on, now.0))));
                    assert(together(on, held@, false) == holds(made_of(on, held@[0].0)));
                }
            }
        } else {
            held.push(part);
            proof! {
                assert forall|on: On| #[trigger] together(on, held@, false) == read_left(on, joins@, all, i as int) by {
                    lemma_one_more(on, was, now);
                    if i == 0 {
                        assert(held@ =~= seq![now]);
                        assert(together(on, held@, false) == holds(made_of(on, held@[0].0)));
                    }
                }
            }
        }
        i += 1;
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    proof_decl! { let ghost last = held@; }
    let (one, range) = any_of(held, places);
    proof! {
        if all.len() > 1 {
            assert forall|on: On, e: Expr| e.says == one.says implies holds(#[trigger] made_of(on, e)) == read_left(on, joins@, all, joins@.len() as int) by {
                assert(together(on, last, false) == read_left(on, joins@, all, i - 1));
                if last.len() == 1 {
                    assert(one == last[0].0);
                    assert(e.says is Xor);
                    lemma_connective(on, e);
                    lemma_connective(on, one);
                    assert(together(on, last, false) == holds(made_of(on, one)));
                } else {
                    assert(holds(made_of(on, e)) == together(on, last, false));
                }
            }
        }
    }
    (one.says, range)
}

/// Parts with `OR` between them as one expression.
#[verus_spec(r =>
    requires
        full(parts@, false),
    ensures
        r.1 == spanned(parts@),
        parts@.len() == 1 ==> r == parts@[0],
        parts@.len() != 1 ==> forall|on: On, e: Expr|
            e.says == r.0.says ==> holds(#[trigger] made_of(on, e)) == together(on, parts@, false),
        forall|on: On| holds(#[trigger] made_of(on, r.0)) == together(on, parts@, false),
)]
fn any_of(mut parts: Vec<(Expr, Range)>, places: &Places<'_>) -> (Expr, Range) {
    proof_decl! { let ghost all = parts@; }
    #[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
    if parts.len() == 1 {
        if let Some(one) = parts.pop() {
            proof! {
                assert forall|on: On| holds(#[trigger] made_of(on, one.0)) == together(on, all, false) by {
                    assert(together(on, all, false) == holds(made_of(on, all[0].0)));
                }
            }
            return one;
        }
    }
    proof! {
        lemma_flat_full(all, false);
        if all.len() == 0 {
            assert(flat(all, false).len() == 0);
        }
    }
    let (says, range) = chain(parts, false);
    let one = made(says, range, places);
    (one, range)
}

/// An expression that is no node of its own.
#[verus_spec(r => ensures r.says == says && r.read == range)]
fn made(says: Says, range: Range, places: &Places<'_>) -> Expr {
    Expr {
        at: at_of(places, range),
        outer: at_of(places, range),
        read: range,
        says,
    }
}

#[verus_spec(r => ensures r == joined_by_sign(of))]
fn join(of: K) -> Join {
    match of {
        K::PLUS => Join::Plus,
        K::MINUS => Join::Minus,
        K::DOT => Join::Point,
        K::STAR => Join::Times,
        K::SLASH => Join::Over,
        _ => Join::Modulo,
    }
}

// ---- The stages ----

/// The first name or text a stage has of its own.
// unproved(library): it walks the parser's tree
fn first_name(of: &Node) -> Option<Node> {
    of.children()
        .find(|n| matches!(n.kind(), K::IDENTIFIER | K::STR))
}

/// The words of an argument list between its options.
// unproved(library): it walks the parser's tree
fn arguments(of: &Node) -> Vec<Node> {
    child(of, K::ARGUMENT_LIST)
        .map(|list| nodes(&list))
        .unwrap_or_default()
        .into_iter()
        .filter(|n| n.kind() != K::COMMAND_OPTION)
        .collect()
}

// unproved(library): it walks the parser's tree
fn words(of: &Node) -> Vec<Word> {
    let words = arguments(of).into_iter().map(|one| {
        let kind = match one.kind() {
            K::NUMBER => WordKind::Number,
            K::IDENTIFIER => WordKind::Name,
            K::STR => WordKind::Quoted,
            K::FUNCTION_CALL => WordKind::Call(match nodes(&one).as_slice() {
                [how, field] if field.kind() != K::MACRO_CALL => Some((word(how), name(field))),
                _ => None,
            }),
            _ => WordKind::Other,
        };
        Word {
            kind,
            text: text(&one),
            name: name(&one),
        }
    });
    words.collect()
}

/// The parts of an `eval`; `None` where one is no assignment.
// unproved(library): it walks the parser's tree
fn assigned(of: &Node, places: &Places<'_>) -> Option<Vec<Assigned>> {
    let all = of.children().map(|one| {
        if one.kind() != K::ASSIGNMENT {
            return None;
        }
        let parts = nodes(&one);
        Some(Assigned {
            at: place(places, &one),
            minus: has(&one, K::MINUS),
            name: parts.first().map(name).unwrap_or_default(),
            value: match parts.as_slice() {
                [_, value] => Some(expr(value, places).0),
                _ => None,
            },
        })
    });
    all.collect()
}

// unproved(library): it walks the parser's tree
fn counts(of: &Node, places: &Places<'_>) -> Counts {
    let over = child(of, K::OVER_CLAUSE)
        .map(|o| nodes(&o))
        .unwrap_or_default();
    let over = over
        .iter()
        .map(|one| (one.kind() == K::IDENTIFIER).then(|| name(one)));
    Counts {
        items: items(of, places),
        by: by(of),
        over: over.collect(),
        has_where: child(of, K::CHART_WHERE).is_some(),
    }
}

/// The names after `by`, `None` where one is no name.
// unproved(library): it walks the parser's tree
fn by(of: &Node) -> Option<Vec<String>> {
    let Some(clause) = child(of, K::BY_CLAUSE) else {
        return Some(Vec::new());
    };
    clause
        .children()
        .filter(|part| part.kind() != K::COMMAND_OPTION)
        .map(|part| matches!(part.kind(), K::IDENTIFIER | K::STR).then(|| name(&part)))
        .collect()
}

/// The items of a stats command, in order.
// unproved(library): it walks the parser's tree
fn items(of: &Node, places: &Places<'_>) -> Vec<Item> {
    of.children()
        .filter(|n| matches!(n.kind(), K::AGGREGATE_ITEM | K::MACRO_CALL))
        .map(|one| Item {
            at: place(places, &one),
            same: same(&one),
            asks: aggregation(&one, places),
        })
        .collect()
}

/// The function of an item and what it reads, as they are written.
// unproved(library): it walks the parser's tree
fn same(item: &Node) -> Option<(String, String)> {
    let parts = nodes(item);
    let call = parts.first()?;
    Some(match (call.kind(), nodes(call).as_slice()) {
        (K::FUNCTION_CALL, [word, of]) if of.kind() == K::FUNCTION_CALL => (text(word), text(of)),
        (K::FUNCTION_CALL, [word, of]) => (text(word), name(of)),
        // `count()` is `count(*)`, not `count`.
        (K::FUNCTION_CALL, [word]) => (text(word), "*".to_owned()),
        _ => (text(call), String::new()),
    })
}

/// `count`, `sum(x) as s`; `None` for what has not that shape.
// unproved(library): it walks the parser's tree
fn aggregation(item: &Node, places: &Places<'_>) -> Option<Aggregation> {
    if item.kind() != K::AGGREGATE_ITEM {
        return None;
    }
    // `count, sum(x) as s` may be one item or several.
    let parts = nodes(item);
    let named = has(item, K::AS_KW);
    let (call, alias) = match parts.as_slice() {
        [call] if !named => (call, None),
        [call, alias] if named => (call, Some(alias)),
        _ => return None,
    };
    if call.kind() == K::GLOB || alias.is_some_and(|a| a.kind() == K::GLOB || joins(a)) {
        return None;
    }
    let (function, arg) = match call.kind() {
        K::FUNCTION_CALL => match nodes(call).as_slice() {
            // Splunk reads `count()` as `count(*)`: a column for each field.
            [name] => {
                return Some(Aggregation {
                    function: text(name),
                    alias: alias.map(self::name),
                    of: Some(Reads::Other),
                });
            }
            [name, arg] => (text(name), Some(arg.clone())),
            _ => return None,
        },
        K::IDENTIFIER => (text(call), None),
        _ => return None,
    };
    let of = arg.map(|arg| match arg.kind() {
        K::FUNCTION_CALL => {
            let parts = nodes(&arg);
            Reads::Call {
                text: name(&arg),
                word: parts.first().map(word).unwrap_or_default(),
                inner: match parts.as_slice() {
                    [_, inner] => Some(expr(inner, places).0),
                    _ => None,
                },
            }
        }
        K::IDENTIFIER | K::STR => Reads::Name(place(places, &arg), name(&arg)),
        _ => Reads::Other,
    });
    Some(Aggregation {
        function,
        alias: alias.map(name),
        of,
    })
}

// unproved(library): it walks the parser's tree
fn tstats(of: &Node, places: &Places<'_>) -> Tstats {
    let model = of
        .children_with_tokens()
        .skip_while(|e| e.kind() != K::FROM_KW)
        .find_map(|e| e.into_node())
        .filter(|n| matches!(n.kind(), K::IDENTIFIER | K::STR))
        .map(|n| name(&n));
    // `from sid=` and namespaces are no model and no events.
    let other =
        model.is_some() != has(of, K::DATAMODEL_KW) || model.is_none() && has(of, K::FROM_KW);
    let source = match model {
        _ if other => Source::Other,
        Some(model) => Source::Model(model),
        None => Source::Events,
    };
    Tstats {
        items: items(of, places),
        by: by(of),
        has_macro: of.children().any(|n| n.kind() == K::MACRO_CALL),
        source,
        terms: child(of, K::SEARCH_EXPRESSION).map(|e| terms(&e, true, places)),
    }
}

/// The names a stage lists, `None` where one is no name.
// unproved(library): it walks the parser's tree
fn listed(of: &Node) -> Option<Vec<String>> {
    words_of(of)
        .iter()
        .filter(|w| {
            !w.iter()
                .any(|n| matches!(n.kind(), K::COMMAND_OPTION | K::DEDUP_OPTION))
        })
        .map(|w| written(w))
        .collect()
}

/// `a as b`: the two names of an item.
// unproved(library): it walks the parser's tree
fn pair(of: &Node) -> Option<(String, String)> {
    // A macro alone is no item, whatever it holds.
    if of.kind() != K::RENAME_ITEM {
        return None;
    }
    match words_of(of).as_slice() {
        // `count(x)` is a column's name. A condition is none, and would be lost.
        [old, new] if has(of, K::AS_KW) && !old.iter().chain(new).any(joins) => {
            Some((written(old)?, written(new)?))
        }
        _ => None,
    }
}

// ---- The words of a table command ----

/// Whether a command reads its arguments as words that end at a blank or a
/// comma.
// unproved(library): it walks the parser's tree
fn is_listed(of: K) -> bool {
    matches!(
        of,
        K::TABLE_COMMAND
            | K::FIELDS_COMMAND
            | K::RENAME_COMMAND
            | K::DEDUP_COMMAND
            | K::SORT_COMMAND
            | K::HEAD_COMMAND
            | K::TAIL_COMMAND
            | K::REX_COMMAND
            | K::FILLNULL_COMMAND
            | K::MVEXPAND_COMMAND
            | K::MAKEMV_COMMAND
    )
}

/// The children of a node, those that touch together: the parser cuts a word at
/// a quote, `"a"b`, and Splunk reads on to a blank or a comma.
// unproved(library): it walks the parser's tree
fn words_of(of: &Node) -> Vec<Vec<Node>> {
    let mut words: Vec<Vec<Node>> = Vec::new();
    for node in of.children() {
        match words.last_mut() {
            Some(word) if word.last().is_some_and(|last| touch(last, &node)) => word.push(node),
            _ => words.push(vec![node]),
        }
    }
    words
}

/// Whether nothing stands between a node and the next.
// unproved(library): it walks the parser's tree
fn touch(first: &Node, then: &Node) -> bool {
    first.text_range().end() == then.text_range().start()
        && !first.text().to_string().ends_with(char::is_whitespace)
        && !then.text().to_string().starts_with(char::is_whitespace)
}

/// Whether a word is made of names alone.
// unproved(library): it walks the parser's tree
fn is_name(word: &[Node]) -> bool {
    word.iter()
        .all(|n| matches!(n.kind(), K::IDENTIFIER | K::STR | K::GLOB))
}

/// The name a word writes, a wildcard too; none where a part of it is no name,
/// or a macro that nobody gave stands in it.
// unproved(library): it walks the parser's tree
fn written(word: &[Node]) -> Option<String> {
    let macros = word.iter().any(|n| {
        n.descendants_with_tokens()
            .any(|e| e.kind() == K::MACRO_TOKEN)
    });
    if macros || !is_name(word) {
        return None;
    }
    Some(argument_name(&word.iter().map(text).collect::<String>()))
}

/// The name of a word that names one field: none for a wildcard.
// unproved(library): it walks the parser's tree
fn field(word: &[Node]) -> Option<String> {
    let glob = word.iter().any(|n| n.kind() == K::GLOB);
    written(word).filter(|_| !glob)
}

/// Whether a command has a word of several parts that are not all names, such
/// as `value="x"a`, which is the value `xa`.
// unproved(library): it walks the parser's tree
fn cut_apart(of: &Node) -> bool {
    words_of(of).iter().any(|w| w.len() > 1 && !is_name(w))
}

// unproved(library): it walks the parser's tree
fn tested(of: &Node) -> Option<Tested> {
    let parts = nodes(&child(of, K::ARGUMENT_LIST)?);
    let [part] = parts.as_slice() else {
        return None;
    };
    match part.kind() {
        K::STR => Some(Tested::Text(text(part))),
        K::COMMAND_OPTION | K::COMPARISON => Some(Tested::Compared(text(part))),
        _ => None,
    }
}

/// What the one pattern of a `rex` holds: what is between its quotes, or all of
/// one without quotes. Splunk reads a backslash the same in both.
// unproved(library): it walks the parser's tree
fn pattern(of: &Node) -> Option<String> {
    let patterns: Vec<Node> = of
        .children()
        .filter(|n| matches!(n.kind(), K::STR | K::SEARCH_WORD))
        .collect();
    let [pattern] = patterns.as_slice() else {
        return None;
    };
    let written = text(pattern);
    if pattern.kind() == K::STR {
        return quoted(&written).map(|(inside, _)| inside.to_owned());
    }
    // Quotes and macros inside a word are read in a way of their own.
    let macros = pattern
        .descendants_with_tokens()
        .any(|e| e.kind() == K::MACRO_TOKEN);
    (!macros && !written.contains(['"', '`'])).then_some(written)
}

// unproved(library): it walks the parser's tree
fn cut(of: &Node) -> Cut {
    Cut {
        other: of
            .children()
            .any(|n| !matches!(n.kind(), K::NUMBER | K::COMMAND_OPTION)),
        parts: of.children().next().is_some(),
        number: child(of, K::NUMBER).map(|n| text(&n)),
    }
}

// unproved(library): it walks the parser's tree
fn sort(of: &Node) -> Sort {
    Sort {
        number: child(of, K::NUMBER).map(|n| text(&n)),
        turned: tokens(of).iter().any(|k| matches!(k, K::DESC_KW | K::D_KW)),
        keys: of
            .children()
            .filter(|n| n.kind() == K::SORT_ITEM)
            .map(|n| sort_key(&n))
            .collect(),
    }
}

// unproved(library): it walks the parser's tree
fn sort_key(item: &Node) -> Option<SortKey> {
    let inner = item.children().next()?;
    let start = usize::from(item.text_range().start());
    let sign = match tokens(item).first() {
        Some(K::MINUS) => Some(true),
        Some(K::PLUS) => Some(false),
        _ => None,
    };
    let (how, name) = if inner.kind() == K::FUNCTION_CALL {
        let parts = nodes(&inner);
        let [how, name] = parts.as_slice() else {
            return None;
        };
        (Some(word(how)), field(std::slice::from_ref(name))?)
    } else {
        (None, field(std::slice::from_ref(&inner))?)
    };
    Some(SortKey {
        sign,
        apart: usize::from(inner.text_range().start()) > start + 1,
        how,
        name,
    })
}

// unproved(library): it walks the parser's tree
fn dedup(of: &Node) -> Dedup {
    let mut found = Dedup {
        other: false,
        names: Vec::new(),
        keys: Vec::new(),
        number: child(of, K::NUMBER).map(|n| text(&n)),
    };
    for word in words_of(of) {
        match word.first().map(Node::kind) {
            Some(K::SORT_ITEM) => found.keys.extend(word.iter().map(sort_key)),
            Some(K::NUMBER | K::DEDUP_OPTION) => {}
            _ => match field(&word) {
                Some(name) => found.names.push(name),
                None => found.other = true,
            },
        }
    }
    found
}

/// What `makemv` says: its field is its last name that is not the delimiter.
// unproved(library): it walks the parser's tree
fn makemv(of: &Node) -> Makemv {
    let by = value_after(of, K::DELIM_KW);
    let is_read = by.as_ref().is_none_or(|n| {
        matches!(
            n.kind(),
            K::STR | K::IDENTIFIER | K::NUMBER | K::SEARCH_WORD | K::GLOB
        )
    });
    let field = words_of(of)
        .iter()
        .rfind(|w| is_name(w) && w.first() != by.as_ref())
        .and_then(|w| field(w))
        .filter(|_| is_read);
    Makemv {
        by: by.map(|n| argument_name(&text(&n))),
        field,
        // What stands before it says (`pipeline`).
        joined: false,
    }
}

/// The node after a word of a stage and its `=`.
// unproved(library): it walks the parser's tree
fn value_after(of: &Node, word: K) -> Option<Node> {
    let mut parts = of
        .children_with_tokens()
        .skip_while(|e| e.kind() != word)
        .skip(1);
    parts.find_map(|e| e.into_node())
}

/// The pipeline of the subsearch that `append` and `join` take.
// unproved(library): it walks the parser's tree
fn appended(of: &Node, places: &Places<'_>) -> Option<Pipeline> {
    let search = child(of, K::SUBSEARCH)
        .or_else(|| arguments(of).into_iter().find(|n| n.kind() == K::SUBSEARCH));
    let inner = child(&search?, K::PIPELINE)?;
    Some(pipeline(&inner, places))
}

/// The fields that `join` names; none where a macro stands among them, which may be any.
// unproved(library): it walks the parser's tree
fn joined(of: &Node) -> Vec<String> {
    if child(of, K::MACRO_CALL).is_some() {
        return Vec::new();
    }
    of.children()
        // `sum(x)` is a column's name.
        .filter(|n| matches!(n.kind(), K::IDENTIFIER | K::STR | K::FUNCTION_CALL))
        .map(|n| name(&n))
        .collect()
}

/// The pipelines of a `multisearch`; `None` where a part is no subsearch.
// unproved(library): it walks the parser's tree
fn searches(of: &Node, places: &Places<'_>) -> Option<Vec<Option<Pipeline>>> {
    let parts = arguments(of);
    if parts.iter().any(|p| p.kind() != K::SUBSEARCH) {
        return None;
    }
    let pipelines = parts
        .iter()
        .map(|p| child(p, K::PIPELINE).map(|p| pipeline(&p, places)));
    Some(pipelines.collect())
}

// unproved(library): it walks the parser's tree
fn lookup(of: &Node) -> Option<Lookup> {
    let mut found = Lookup {
        name: None,
        keys: Vec::new(),
        outputs: Vec::new(),
        only_new: false,
    };
    let mut after = false;
    for part in of.children_with_tokens() {
        match part.kind() {
            K::OUTPUT_KW => after = true,
            K::OUTPUTNEW_KW => (after, found.only_new) = (true, true),
            K::LOOKUP_FIELD => {
                let Some(part) = part.as_node() else { continue };
                let field = name(&part.children().next()?);
                let alias = child(part, K::LOOKUP_ALIAS).and_then(|a| a.children().next());
                if alias.as_ref().is_some_and(|n| n.kind() == K::MACRO_CALL) {
                    return None;
                }
                let alias = alias.map_or_else(|| field.clone(), |n| name(&n));
                if after {
                    found.outputs.push((field, alias));
                } else {
                    found.keys.push((field, alias));
                }
            }
            K::IDENTIFIER | K::STR if found.name.is_none() => {
                found.name = part.as_node().map(name);
            }
            K::MACRO_CALL | K::SUBSEARCH => return None,
            _ => {}
        }
    }
    Some(found)
}

/// What `take` takes of each name and text of a stage and of the 200 after it, and of the 200
/// after each command whose subsearch it stands in: these read its rows too.
// unproved(library): it walks the parser's tree
fn names_from(of: &Node, take: impl Fn(&Node) -> Option<String>) -> Vec<String> {
    let mut names = BTreeSet::new();
    let after = std::iter::once(of.clone()).chain(of.ancestors().flat_map(|around| {
        std::iter::successors(around.next_sibling(), Node::next_sibling).take(200)
    }));
    for stage in after {
        for node in stage.descendants() {
            if matches!(node.kind(), K::IDENTIFIER | K::STR) {
                names.extend(take(&node));
            }
        }
    }
    names.into_iter().collect()
}

// unproved(library): it walks the parser's tree
fn inputlookup(of: &Node, places: &Places<'_>) -> Option<Inputlookup> {
    let table = first_name(of).filter(|n| !name(n).is_empty())?;
    Some(Inputlookup {
        name: name(&table),
        columns: names_from(of, |node| (*node != table).then(|| name(node))),
        terms: child(of, K::SEARCH_EXPRESSION).map(|e| terms(&e, false, places)),
    })
}

/// The names that a `join` and the stages after it may read as fields: not a
/// value that a term compares with, not a text in quotes of `where` and `eval`,
/// not a function's name, and nothing of the `join`'s own options.
// unproved(library): it walks the parser's tree
fn join_names(of: &Node) -> Vec<String> {
    names_from(of, |node| {
        let parent = node.parent();
        let option = parent
            .as_ref()
            .is_some_and(|p| p.kind() == K::COMMAND_OPTION && p.parent().as_ref() == Some(of));
        let function = parent.is_some_and(|p| {
            p.kind() == K::FUNCTION_CALL && p.children().next().as_ref() == Some(node)
        });
        let value = node
            .ancestors()
            .any(|a| matches!(a.kind(), K::FIELD_VALUE_RHS | K::VALUE_LIST));
        let expression = node
            .ancestors()
            .any(|a| matches!(a.kind(), K::WHERE_COMMAND | K::EVAL_COMMAND));
        let string = expression && node.kind() == K::STR && text(node).starts_with('"');
        if option || function || value || string {
            return None;
        }
        // In an expression, also in the `eval(…)` of an aggregate, single quotes are no part of a
        // field's name.
        let name = name(node);
        Some(match quoted(&name) {
            Some((inside, '\'')) => inside.to_owned(),
            _ => name,
        })
    })
}

// ---- The parser's tree ----

/// The child nodes.
fn nodes(of: &Node) -> Vec<Node> {
    of.children().collect()
}

/// The first child of a kind.
// unproved(library): it walks the parser's tree
fn child(of: &Node, kind: K) -> Option<Node> {
    of.children().find(|n| n.kind() == kind)
}

/// Whether a node has such a token of its own.
fn has(of: &Node, kind: K) -> bool {
    tokens(of).contains(&kind)
}

/// The kinds of a node's own tokens, without white space and comments.
// unproved(library): it walks the parser's tree
fn tokens(of: &Node) -> Vec<K> {
    of.children_with_tokens()
        .filter_map(|e| e.as_token().map(|t| t.kind()))
        .filter(|k| !matches!(k, K::WHITESPACE | K::COMMENT))
        .collect()
}

/// A node's text without the white space around it.
fn text(of: &Node) -> String {
    of.text().to_string().trim().to_owned()
}

/// A node's own text in small letters: an option's name, a command's.
fn word(of: &Node) -> String {
    text(of).to_lowercase()
}

/// The first word of a stage: its command.
// unproved(library): it walks the parser's tree
fn command(of: &Node) -> String {
    of.children_with_tokens()
        .find(|e| !matches!(e.kind(), K::WHITESPACE | K::COMMENT))
        .map(|e| {
            e.as_token()
                .map(|t| t.text().to_owned())
                .or_else(|| e.as_node().map(text))
                .unwrap_or_default()
                .to_lowercase()
        })
        .unwrap_or_default()
}

/// What a quoted word holds between its quotes, as it is written, and the
/// quote; `None` for a word without.
#[verus_spec(r =>
    ensures
        match r {
            Some((inside, quote)) => spelled::quoted_in(of@) == Some((inside@, quote)),
            None => spelled::quoted_in(of@) is None,
        },
)]
pub(super) fn quoted(of: &str) -> Option<(&str, char)> {
    let many = of.unicode_len();
    if many == 0 {
        return None;
    }
    let quote = of.get_char(0);
    if quote != '"' && quote != '\'' {
        return None;
    }
    let end = if many > 1 && of.get_char(many - 1) == quote {
        many - 1
    } else {
        many
    };
    let inside = of.substring_char(1, end);
    proof! {
        if many > 1 && of@[many - 1] == quote {
            assert(inside@ =~= of@.skip(1).drop_last());
        } else {
            assert(inside@ =~= of@.skip(1));
        }
    }
    Some((inside, quote))
}

/// A string of `eval`, `where`, `rex` and `regex`: `\"` is a quote and `\\` a
/// backslash; any other backslash stands for itself.
#[verus_spec(r =>
    ensures
        r@ == unslashed(of@),
)]
pub(super) fn unescaped(of: &str) -> String {
    let s = characters(of);
    let mut out = String::new();
    let mut i = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(out@ + unslashed(s@) =~= unslashed(s@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == of@,
            out@ + unslashed(s@.skip(i as int)) == unslashed(of@),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let two = s[i] == '\\' && i + 1 < s.len() && (s[i + 1] == '\\' || s[i + 1] == '"');
        let (c, next) = if two {
            (s[i + 1], i + 2)
        } else {
            (s[i], i + 1)
        };
        proof! {
            let rest = s@.skip(i as int);
            assert(rest.skip(next - i) =~= s@.skip(next as int));
            assert(unslashed(rest) == seq![c] + unslashed(s@.skip(next as int)));
            assert(out@.push(c) + unslashed(s@.skip(next as int)) =~= out@ + unslashed(rest));
        }
        out.push(c);
        i = next;
    }
    proof! { assert(out@ =~= unslashed(of@)); }
    out
}

/// The name a field, an alias or a table is written with. Single quotes are a
/// part of it: they take a name out of them in an expression alone.
fn name(of: &Node) -> String {
    written_name(&text(of))
}

/// The name a text writes: without its double quotes.
#[verus_spec(r =>
    ensures
        r@ == spelled::written(written@),
)]
pub(super) fn written_name(written: &str) -> String {
    match quoted(written) {
        Some((inside, '"')) => unescaped(inside),
        _ => written.to_owned(),
    }
}

/// The name or value that a word of a table command writes: a double quote is
/// no part of it wherever it stands, `\"` is a quote and `\\` a backslash, and
/// any other backslash stands for itself (measured).
#[verus_spec(r =>
    ensures
        r@ == spelled::bare(written@),
)]
fn argument_name(written: &str) -> String {
    let s = characters(written);
    let mut out = String::new();
    let mut i = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(out@ + spelled::bare(s@) =~= spelled::bare(s@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == written@,
            out@ + spelled::bare(s@.skip(i as int)) == spelled::bare(written@),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let two = s[i] == '\\' && i + 1 < s.len() && (s[i + 1] == '\\' || s[i + 1] == '"');
        let (c, next) = if two {
            (s[i + 1], i + 2)
        } else {
            (s[i], i + 1)
        };
        proof! { assert(s@.skip(i as int).skip(next - i) =~= s@.skip(next as int)); }
        if two || c != '"' {
            proof! {
                assert(out@.push(c) + spelled::bare(s@.skip(next as int))
                    =~= out@ + spelled::bare(s@.skip(i as int)));
            }
            out.push(c);
        }
        i = next;
    }
    proof! { assert(out@ =~= spelled::bare(written@)); }
    out
}

/// The options of a stage, `name=value`, wherever they stand in it.
// unproved(library): it walks the parser's tree
fn options(of: &Node) -> Vec<(String, Node)> {
    let here = |n: &Node| {
        matches!(
            n.kind(),
            K::COMMAND_OPTION | K::DEDUP_OPTION | K::TSTATS_OPTION
        )
    };
    of.children()
        .flat_map(|n| {
            if matches!(n.kind(), K::ARGUMENT_LIST | K::BY_CLAUSE | K::OVER_CLAUSE) {
                n.children().filter(here).collect::<Vec<_>>()
            } else {
                Some(n).filter(here).into_iter().collect()
            }
        })
        .map(|n| {
            let written = text(&n);
            let name = written.split('=').next().unwrap_or_default().trim();
            (name.to_lowercase(), n)
        })
        .collect()
}

/// The value of an option, without its double quotes.
fn value(option: &Node) -> String {
    after_sign(&text(option))
}

/// What stands after the `=` of an option.
#[verus_spec(r =>
    ensures
        r@ == spelled::written(spelled::equalled(written@)),
)]
fn after_sign(written: &str) -> String {
    let value = after_equals(written);
    match quoted(value.as_str()) {
        Some((inside, '"')) => unescaped(inside),
        _ => value,
    }
}

/// What stands after the `=` of an option, as it is written.
#[verus_spec(r =>
    ensures
        r@ == spelled::equalled(written@),
)]
fn after_equals(written: &str) -> String {
    let s = characters(written);
    let at = place_of(&s, 0, s.len(), '=');
    proof! { assert(s@.subrange(0, s@.len() as int) =~= s@); }
    if at < s.len() {
        let value = piece(s.as_slice(), at + 1, s.len());
        proof! { assert(value@ =~= written@.skip(at + 1)); }
        value.as_str().trim().to_owned()
    } else {
        String::new()
    }
}

/// `t`, `true` and `1`, or `f`, `false` and `0`, in any case of `A` to `Z`. No character beside
/// those has one of these letters as its small one, so this is also what Unicode's small letters
/// of the value would say.
#[verus_spec(r =>
    ensures
        r == rows::flag(fold(Case::Ascii, value@)),
)]
pub(super) fn flag(value: &str) -> Option<bool> {
    let s = characters(value);
    let mut small = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == value@,
            small@ =~= fold(Case::Ascii, value@).take(i as int),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        small.push(s[i].to_ascii_lowercase());
        i += 1;
    }
    proof! { assert(small@ =~= fold(Case::Ascii, value@)); }
    let small = small.as_str();
    if small == "t" || small == "true" || small == "1" {
        Some(true)
    } else if small == "f" || small == "false" || small == "0" {
        Some(false)
    } else {
        None
    }
}

/// A condition as its connectives, whatever its parentheses: a chain of one
/// connective is one part.
enum Cond {
    /// `and`, written or not.
    All(Vec<Cond>),
    /// `or`.
    Any(Vec<Cond>),
    /// `not`, with where it is.
    Not(Box<Cond>, (usize, usize)),
    /// One of two, and not both.
    Xor(Box<Cond>, Box<Cond>),
    /// Anything else.
    One(Node),
}

// unproved(library): it walks the parser's tree
fn range(of: &Node) -> (usize, usize) {
    // A node may end in white space, which is no part of what it says.
    let start = usize::from(of.text_range().start());
    let mut last = of.last_token();
    while let Some(token) = last {
        let from = usize::from(token.text_range().start());
        let said = token.text().trim_end().len();
        if from < start {
            break;
        }
        if said > 0 {
            return (start, from + said);
        }
        last = token.prev_token();
    }
    (start, start)
}

impl Cond {
    /// Where it is.
    // unproved(library): it walks the parser's tree
    fn range(&self) -> (usize, usize) {
        match self {
            Self::All(of) | Self::Any(of) => (
                of.first().map_or(0, |c| c.range().0),
                of.last().map_or(0, |c| c.range().1),
            ),
            Self::Not(_, at) => *at,
            Self::Xor(a, b) => (a.range().0, b.range().1),
            Self::One(node) => range(node),
        }
    }

    fn all(of: Vec<Self>) -> Self {
        Self::chain(of, true)
    }

    fn any(of: Vec<Self>) -> Self {
        Self::chain(of, false)
    }

    // unproved(library): it walks the parser's tree
    fn chain(of: Vec<Self>, and: bool) -> Self {
        let mut flat = Vec::with_capacity(of.len());
        for one in of {
            match one {
                Self::All(more) if and => flat.extend(more),
                Self::Any(more) if !and => flat.extend(more),
                one => flat.push(one),
            }
        }
        if flat.len() == 1
            && let Some(one) = flat.pop()
        {
            return one;
        }
        if and {
            Self::All(flat)
        } else {
            Self::Any(flat)
        }
    }
}

/// An expression of `eval` or `where` as a condition: `None` where it has no
/// connective at its top, and is a comparison, a call or a value.
// unproved(library): it walks the parser's tree
fn condition(of: &Node) -> Cond {
    match of.kind() {
        K::PAREN_EXPR => match of.children().next() {
            Some(inner) => condition(&inner),
            None => Cond::One(of.clone()),
        },
        K::UNARY_EXPR if tokens(of).iter().any(|k| is_not(*k)) => match of.children().next() {
            Some(inner) => Cond::Not(Box::new(condition(&inner)), range(of)),
            None => Cond::One(of.clone()),
        },
        K::BIN_EXPR => {
            let joins = tokens(of);
            let parts: Vec<Node> = nodes(of);
            if joins.is_empty() || parts.len() != joins.len() + 1 {
                Cond::One(of.clone())
            } else if joins.iter().all(|k| is_and(*k)) {
                Cond::all(parts.iter().map(condition).collect())
            } else if joins.iter().all(|k| is_or(*k)) {
                let mut parts = parts.iter().map(condition);
                let mut held: Vec<Cond> = parts.next().into_iter().collect();
                for (join, part) in joins.iter().zip(parts) {
                    if *join == K::XOR_KW {
                        let before = Cond::any(std::mem::take(&mut held));
                        held.push(Cond::Xor(Box::new(before), Box::new(part)));
                    } else {
                        held.push(part);
                    }
                }
                Cond::any(held)
            } else {
                Cond::One(of.clone())
            }
        }
        _ => Cond::One(of.clone()),
    }
}

#[verus_spec(r => ensures r == negates(k))]
fn is_not(k: K) -> bool {
    matches!(k, K::NOT_KW | K::NOT_LOWER_KW | K::BANG)
}

#[verus_spec(r => ensures r == conjoins(k))]
fn is_and(k: K) -> bool {
    matches!(k, K::AND_KW | K::AND_LOWER_KW)
}

#[verus_spec(r => ensures r == disjoins(k))]
fn is_or(k: K) -> bool {
    matches!(k, K::OR_KW | K::OR_LOWER_KW | K::XOR_KW)
}

/// Whether a name of a search says when, and is no field. In small letters only: `Earliest`
/// is one.
#[verus_spec(r =>
    ensures
        r == terms::window_word(name@),
)]
pub(super) fn is_when(name: &str) -> bool {
    name == "earliest"
        || name == "latest"
        || name == "_index_earliest"
        || name == "_index_latest"
        // The older ones.
        || name == "starttime"
        || name == "endtime"
        || name == "timeformat"
        || name == "starttimeu"
        || name == "endtimeu"
        || name == "daysago"
        || name == "hoursago"
        || name == "minutesago"
        || name == "monthsago"
        || name == "startdaysago"
        || name == "starthoursago"
        || name == "startminutesago"
        || name == "startmonthsago"
        || name == "enddaysago"
        || name == "endhoursago"
        || name == "endminutesago"
        || name == "endmonthsago"
        || name == "searchtimespandays"
        || name == "searchtimespanhours"
        || name == "searchtimespanminutes"
        || name == "searchtimespanmonths"
}

/// `earliest=-1h`: the word and its value. A sign that is not `=`, and `IN`, set the window too.
// unproved(library): it walks the parser's tree
fn when(of: &Node) -> Option<(String, String)> {
    if !matches!(of.kind(), K::FIELD_VALUE | K::IN_CLAUSE) {
        return None;
    }
    let field = child(of, K::FIELD_REF)?;
    let word = name(&field);
    // `tstats` takes a word in quotes for a field (measured).
    if !is_when(&word) || text(&field).starts_with('"') && of_tstats(of) {
        return None;
    }
    let written = text(of);
    let rest = written.get(text(&field).len()..)?.trim();
    Some(match rest.strip_prefix('=') {
        Some(value) => (word, timed(value)),
        None => {
            let end = rest.find(|c| !"!<>=IN".contains(c)).unwrap_or(rest.len());
            let (sign, value) = rest.split_at(end);
            (format!("{word}{sign}"), timed(value))
        }
    })
}

/// Whether a term is one of `tstats`, and not of a search in it.
// unproved(library): it walks the parser's tree
fn of_tstats(term: &Node) -> bool {
    let search = [K::TSTATS_COMMAND, K::SEARCH_COMMAND, K::BARE_SEARCH];
    let of = term.ancestors().find(|n| search.contains(&n.kind()));
    of.is_some_and(|n| n.kind() == K::TSTATS_COMMAND)
}

/// The value of a term that sets the window, without its quotes.
#[verus_spec(r =>
    ensures
        r@ == spelled::timed_of(value@),
)]
fn timed(value: &str) -> String {
    let value = value.trim();
    match quoted(value) {
        Some((inside, _)) => inside.to_owned(),
        None => value.to_owned(),
    }
}

/// The terms of a search as a condition, `NOT` before `OR` before `AND`, and
/// the terms that set the window. `None` where nothing is asked.
// unproved(library): it walks the parser's tree
fn search(of: &Node, generates: bool) -> (Option<Cond>, Vec<Node>) {
    let mut times = Vec::new();
    let mut and: Vec<Cond> = Vec::new();
    let mut or: Vec<Cond> = Vec::new();
    let mut nots: Vec<usize> = Vec::new();
    let mut joined = false;
    let mut items = of.children().peekable();
    while let Some(item) = items.next() {
        let start = usize::from(item.text_range().start());
        if item.kind() == K::SEARCH_BOOLEAN {
            match text(&item).as_str() {
                "NOT" => nots.push(start),
                "OR" => joined = true,
                _ => {}
            }
            continue;
        }
        // One of the branches of an `OR` is asked of the events of that branch alone.
        let branch = joined
            || items
                .peek()
                .is_some_and(|n| n.kind() == K::SEARCH_BOOLEAN && text(n) == "OR");
        if generates && nots.is_empty() && !branch && when(&item).is_some() {
            times.push(item);
            continue;
        }
        let mut one = match item.kind() {
            K::SEARCH_GROUP => {
                match child(&item, K::SEARCH_EXPRESSION).and_then(|inner| search(&inner, false).0) {
                    Some(inner) => inner,
                    None => continue,
                }
            }
            _ => Cond::One(item.clone()),
        };
        let end = range(&item).1;
        for from in nots.drain(..).rev() {
            one = Cond::Not(Box::new(one), (from, end));
        }
        if joined {
            or.push(one);
        } else {
            if !or.is_empty() {
                and.push(Cond::any(std::mem::take(&mut or)));
            }
            or.push(one);
        }
        joined = false;
    }
    if !or.is_empty() {
        and.push(Cond::any(or));
    }
    ((!and.is_empty()).then(|| Cond::all(and)), times)
}

/// Whether a stage begins its pipeline, so that a search there reads the index.
// unproved(library): it walks the parser's tree
fn first(stage: &Node) -> bool {
    stage.parent().is_none_or(|p| {
        p.children()
            .next()
            .is_some_and(|n| n.text_range() == stage.text_range())
    })
}

/// The condition a node is, where it is one.
// unproved(library): it walks the parser's tree
fn connected(node: &Node) -> Option<Cond> {
    match node.kind() {
        K::BARE_SEARCH => search(node, first(node)).0,
        K::SEARCH_EXPRESSION => {
            let reads = node.parent().is_some_and(|p| {
                p.kind() == K::TSTATS_COMMAND || (p.kind() == K::SEARCH_COMMAND && first(&p))
            });
            search(node, reads).0
        }
        K::BIN_EXPR | K::UNARY_EXPR | K::PAREN_EXPR => Some(condition(node)),
        _ => None,
    }
}

/// Whether a connective stands anywhere in a node.
// unproved(library): it walks the parser's tree
fn joins(of: &Node) -> bool {
    let mut todo = vec![of.clone()];
    while let Some(node) = todo.pop() {
        if !matches!(connected(&node), Some(Cond::One(_)) | None) {
            return true;
        }
        todo.extend(node.children());
    }
    false
}

/// Every stage and every connective a tree has, for the session to be told. It reads the
/// parser's tree and not the plain one: it is what the result is held to.
// unproved(library): it walks the parser's tree
pub(super) fn outline(of: &Node, expanded: Option<&Expanded>) -> Vec<Seen> {
    let mut seen = Vec::new();
    let places = &Places(expanded);
    let mut todo = vec![of.clone()];
    while let Some(node) = todo.pop() {
        if node.kind() == K::PIPELINE {
            for stage in node.children() {
                seen.push(Seen::Stage(places.span(range(&stage))));
            }
        }
        let cond = connected(&node);
        match cond {
            Some(Cond::One(_)) | None => todo.extend(node.children()),
            Some(cond) => said(&cond, places, &mut seen, &mut todo),
        }
    }
    seen
}

// unproved(library): it walks the parser's tree
fn said(cond: &Cond, places: &Places<'_>, seen: &mut Vec<Seen>, todo: &mut Vec<Node>) {
    let at = places.span(cond.range());
    let spans =
        |of: &[Cond]| -> Vec<ByteSpan> { of.iter().map(|c| places.span(c.range())).collect() };
    match cond {
        Cond::All(of) | Cond::Any(of) => {
            let what = if matches!(cond, Cond::All(_)) {
                Connective::All
            } else {
                Connective::Any
            };
            seen.push(Seen::Connective(at, what, spans(of)));
            for one in of {
                said(one, places, seen, todo);
            }
        }
        Cond::Not(of, _) => {
            seen.push(Seen::Connective(
                at,
                Connective::Not,
                vec![places.span(of.range())],
            ));
            said(of, places, seen, todo);
        }
        Cond::Xor(a, b) => {
            said(a, places, seen, todo);
            said(b, places, seen, todo);
        }
        Cond::One(node) => todo.push(node.clone()),
    }
}

#[cfg(test)]
mod tests {
    use super::{Does, query};

    /// What the last stage, a `makemv`, is told of its field.
    fn told(search: &str) -> Option<bool> {
        let tree = opentide_spl::syntax_tree(search)?;
        let last = query(&tree, None)?.stages.pop()?;
        match last.does {
            Does::Makemv(makemv) => Some(makemv.joined),
            _ => None,
        }
    }

    #[test]
    fn a_list_that_a_command_joined_is_told_to_makemv() {
        let cases = [
            ("index=a | makemv x", false),
            ("index=a | eval x=split(y,\",\") | makemv x", false),
            ("index=a | stats values(x) as x by h | makemv x", true),
            ("index=a | stats list(x) by h | makemv \"list(x)\"", true),
            ("index=a | stats values(*) as * by h | makemv x", true),
            ("index=a | stats first(x) as x by h | makemv x", false),
            ("index=a | stats values(y) as y by x | makemv x", false),
            ("index=a | eventstats values(x) as x by h | makemv x", true),
            ("index=a | streamstats list(y) as x | makemv x", true),
            ("index=a | eventstats max(x) as n by h | makemv x", false),
            ("index=a | makemv delim=\",\" x | makemv x", true),
            ("index=a | makemv delim=\",\" y | makemv x", false),
            ("index=a | mvcombine x | makemv x", true),
            ("index=a | transaction x | makemv x", true),
            (
                "index=a | makemv delim=\",\" x | rename x as y | makemv y",
                true,
            ),
            (
                "index=a | makemv delim=\",\" y | rename x as y | makemv y",
                false,
            ),
            (
                "index=a | makemv delim=\",\" x | rename x* as y* | makemv y",
                true,
            ),
            (
                "index=a | makemv delim=\",\" x | rename x as y | makemv x",
                false,
            ),
            (
                "index=a | makemv delim=\",\" x | eval x=mvdedup(x) | makemv x",
                false,
            ),
            (
                "index=a | makemv delim=\",\" x | fillnull value=0 x | table x | makemv x",
                true,
            ),
            ("index=a | stats values(x) as x | nomv x | makemv x", false),
            (
                "index=a | stats values(x) as x | mvexpand x | makemv x",
                false,
            ),
            // A row that `rex` finds nothing in keeps the list that it had.
            ("index=a | rex \"(?<x>k)\" | makemv x", false),
            (
                "index=a | stats values(x) as x | rex \"(?<x>k)\" | makemv x",
                true,
            ),
            (
                "index=a | append [search index=b | stats values(x) as x] | makemv x",
                true,
            ),
            (
                "index=a | join h [search index=b | stats values(x) as x by h] | makemv x",
                true,
            ),
        ];
        for (search, joined) in cases {
            assert_eq!(told(search), Some(joined), "{search}");
        }
    }
}
