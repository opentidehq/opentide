//! The file name of an imported rule: one `claim` for Sentinel, Defender
//! and Elastic alike, over the run's `Names` (#2660).
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`), over the characters
//! of the stem: the stem returned is never blank and never starts with a dot
//! (a leading dot hides the file), and its case-folded name is none of the
//! names the run already holds; `Names::claim_chars` adds it, so within a
//! run no two files share a stem (no file overwrites another, as #2599 did). The case folding is
//! `str::to_lowercase`, trusted as a function (`docs/internal/proofs.md`).
//! A normal build erases the specs and proofs.

use vstd::prelude::*;

use super::sanitize_filename;

/// `s` in lower case.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == fold(s@))]
pub(crate) fn lowercase(s: &[char]) -> Vec<char> {
    s.iter()
        .collect::<String>()
        .to_lowercase()
        .chars()
        .collect()
}

/// Whether `c` is white space (`is_ws`).
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not RangeInclusive::contains"
)]
#[verus_spec(r => ensures r == is_ws(c))]
pub(crate) fn is_whitespace(c: char) -> bool {
    let v = c as u32;
    (9 <= v && v <= 13)
        || v == 0x20
        || v == 0x85
        || v == 0xA0
        || v == 0x1680
        || (0x2000 <= v && v <= 0x200A)
        || v == 0x2028
        || v == 0x2029
        || v == 0x202F
        || v == 0x205F
        || v == 0x3000
}

/// Whether `a` and `b` are the same characters.
#[verus_spec(r => ensures r == (a@ == b@))]
fn same_chars(a: &[char], b: &[char]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= a.len(),
            a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Whether some name of `taken` is `x`.
#[verus_spec(r => ensures r == taken_has(taken@, x@))]
fn contains_name(taken: &[Vec<char>], x: &[char]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= taken.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] taken@[j]@ != x@,
        decreases taken.len() - i,
    ))]
    while i < taken.len() {
        if same_chars(&taken[i], x) {
            return true;
        }
        i += 1;
    }
    false
}

/// The first position of `s` with a visible character, the end when none.
#[verus_spec(k =>
    ensures
        k <= s.len(),
        forall|j: int| 0 <= j < k ==> !visible(#[trigger] s@[j]),
        k < s.len() ==> visible(s@[k as int]),
)]
fn first_visible(s: &[char]) -> usize {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= s.len(),
            forall|j: int| 0 <= j < k ==> !visible(#[trigger] s@[j]),
        decreases s.len() - k,
    ))]
    while k < s.len() && !is_visible(s[k]) {
        k += 1;
    }
    k
}

/// Whether `c` is visible: neither white space nor a dot.
#[verus_spec(r => ensures r == visible(c))]
fn is_visible(c: char) -> bool {
    c != '.' && !is_whitespace(c)
}

/// The characters of `s` from `from` on.
#[verus_spec(r => requires from <= s.len(), ensures r@ == s@.skip(from as int))]
fn copy_from(s: &[char], from: usize) -> Vec<char> {
    let mut r: Vec<char> = Vec::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s.len(),
            r@ == s@.subrange(from as int, i as int),
        decreases s.len() - i,
    ))]
    while i < s.len() {
        r.push(s[i]);
        proof! {
            assert(s@.subrange(from as int, i as int + 1) =~= s@.subrange(from as int, i as int).push(s@[i as int]));
        }
        i += 1;
    }
    proof! {
        assert(s@.subrange(from as int, s.len() as int) =~= s@.skip(from as int));
    }
    r
}

/// `base`, a space and `tail`.
#[verus_spec(r => ensures r@ == base@ + seq![' '] + tail@)]
fn spaced(base: &[char], tail: &[char]) -> Vec<char> {
    let mut r: Vec<char> = Vec::new();
    r.extend_from_slice(base);
    r.push(' ');
    r.extend_from_slice(tail);
    proof! {
        assert(r@ =~= base@ + seq![' '] + tail@);
    }
    r
}

/// The decimal digits of `n`.
#[verus_verify]
#[expect(clippy::cast_possible_truncation, reason = "a remainder of ten")]
fn digits(n: usize) -> Vec<char> {
    let mut reversed: Vec<char> = Vec::new();
    let mut rest = n;
    if rest == 0 {
        reversed.push('0');
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant true, decreases rest))]
    while rest > 0 {
        let digit = (rest % 10) as u8;
        reversed.push((b'0' + digit) as char);
        rest /= 10;
    }
    let mut r: Vec<char> = Vec::new();
    let mut i = reversed.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 0 <= i <= reversed.len(), decreases i))]
    while i > 0 {
        i -= 1;
        r.push(reversed[i]);
    }
    r
}

/// The stem for a rule named `stem`, among the lowercased names `taken` of
/// the files this run already planned; `short` is what to append when the
/// name is taken (the first characters of the rule's id, sanitized, or
/// nothing); none when every name tried is taken. The stem returned starts
/// with a visible character, so it is never blank and never hidden, and its
/// lowercase name is not in `taken`.
#[expect(
    clippy::vec_init_then_push,
    reason = "Verus has no vec! of characters to put here"
)]
#[verus_spec(r =>
    ensures
        r is Some ==> r->Some_0@.len() > 0 && visible(r->Some_0@[0]) && !taken_has(
            taken@,
            fold(r->Some_0@),
        ),
)]
pub(crate) fn unique_stem_chars(
    stem: &[char],
    short: &[char],
    taken: &[Vec<char>],
) -> Option<Vec<char>> {
    let k = first_visible(stem);
    let base: Vec<char> = if k < stem.len() {
        copy_from(stem, k)
    } else {
        let mut rule: Vec<char> = Vec::new();
        rule.push('r');
        rule.push('u');
        rule.push('l');
        rule.push('e');
        rule
    };
    proof! {
        if k < stem.len() {
            assert(base@[0] == stem@[k as int]);
        }
    }
    let name = lowercase(&base);
    if !contains_name(taken, &name) {
        return Some(base);
    }
    if !short.is_empty() {
        let candidate = spaced(&base, short);
        let name = lowercase(&candidate);
        if !contains_name(taken, &name) {
            return Some(candidate);
        }
    }
    // `taken` holds fewer names than this range: one is free (the counter
    // names differ), so the end of the range is never met.
    let mut n: usize = 2;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            2 <= n,
            base@.len() > 0,
            visible(base@[0]),
        decreases taken.len() + 3 - n,
    ))]
    while n - 2 <= taken.len() {
        let candidate = spaced(&base, &digits(n));
        let name = lowercase(&candidate);
        if !contains_name(taken, &name) {
            return Some(candidate);
        }
        if n == usize::MAX {
            return None;
        }
        n += 1;
    }
    None
}

/// The lowercase names of the files a run planned, each once: the import's
/// plans (`extract::plan`) add the name of each stem they give a file.
#[verus_verify]
pub struct Names {
    names: Vec<Vec<char>>,
}

#[verus_verify]
impl Names {
    /// No names.
    #[verus_spec(r => ensures r@ == Seq::<Seq<char>>::empty())]
    pub fn new() -> Self {
        let names: Vec<Vec<char>> = Vec::new();
        proof! {
            assert(views(names@) =~= Seq::<Seq<char>>::empty());
        }
        Names { names }
    }

    /// The stem for a rule named `stem` (as `unique_stem_chars`), its
    /// lowercase name added: within a run, no two files share a stem.
    #[verus_spec(r =>
        ensures
            distinct(self@),
            distinct(r.0@),
            r.1 is Some ==> r.0@ == self@.push(fold(r.1->Some_0@)) && r.1->Some_0@.len() > 0
                && visible(r.1->Some_0@[0]),
            r.1 is None ==> r.0@ == self@,
    )]
    pub(crate) fn claim_chars(self, stem: &[char], short: &[char]) -> (Self, Option<Vec<char>>) {
        proof! {
            use_type_invariant(&self);
        }
        let mut names = self.names;
        let found = unique_stem_chars(stem, short, names.as_slice());
        match found {
            Some(found) => {
                let name = lowercase(&found);
                proof_decl! { let ghost before = names@; }
                names.push(name);
                proof! {
                    let x = fold(found@);
                    assert(views(names@) =~= views(before).push(x));
                    assert forall|i: int| 0 <= i < before.len() implies #[trigger] views(before)[i] != x by {
                        assert(before[i]@ == views(before)[i]);
                        if before[i]@ == x {
                            assert(taken_has(before, x));
                        }
                    }
                    let all = views(names@);
                    assert forall|i: int, j: int|
                        0 <= i < all.len() && 0 <= j < all.len() && i != j implies #[trigger] all[i] != #[trigger] all[j] by {
                        if i < before.len() && j < before.len() {
                            assert(all[i] == views(before)[i] && all[j] == views(before)[j]);
                        } else if i < before.len() {
                            assert(all[i] == views(before)[i]);
                        } else {
                            assert(all[j] == views(before)[j]);
                        }
                    }
                }
                (Names { names }, Some(found))
            }
            None => (Names { names }, None),
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `s` in lower case, as `str::to_lowercase` writes it: a function of the
/// text, trusted (it holds Unicode's case mappings, which no proof here
/// restates).
pub uninterp spec fn fold(s: Seq<char>) -> Seq<char>;

/// A character with the Unicode `White_Space` property, as `char::is_whitespace` reads it.
pub open spec fn is_ws(c: char) -> bool {
    let v = c as u32;
    (9 <= v <= 13) || v == 0x20 || v == 0x85 || v == 0xA0 || v == 0x1680 || (0x2000 <= v <= 0x200A)
        || v == 0x2028 || v == 0x2029 || v == 0x202F || v == 0x205F || v == 0x3000
}

/// A character a stem may start with: not white space (a blank stem) and not a dot (a hidden file).
pub open spec fn visible(c: char) -> bool {
    !is_ws(c) && c != '.'
}

/// Some name of `taken` is `x`.
pub open spec fn taken_has(taken: Seq<Vec<char>>, x: Seq<char>) -> bool {
    exists|i: int| 0 <= i < taken.len() && #[trigger] taken[i]@ == x
}

/// No two names of `names` are the same.
pub open spec fn distinct(names: Seq<Seq<char>>) -> bool {
    forall|i: int, j: int|
        0 <= i < names.len() && 0 <= j < names.len() && i != j ==> #[trigger] names[i]
            != #[trigger] names[j]
}

/// The characters of each name of `names`.
pub open spec fn views(names: Seq<Vec<char>>) -> Seq<Seq<char>> {
    names.map_values(|name: Vec<char>| name@)
}

impl View for Names {
    type V = Seq<Seq<char>>;

    closed spec fn view(&self) -> Seq<Seq<char>> {
        views(self.names@)
    }
}

impl Names {
    /// No two names are the same.
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        distinct(views(self.names@))
    }
}

} // verus!

impl Default for Names {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for Names {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.to_strings()).finish()
    }
}

impl Names {
    /// The names, in the order they were claimed.
    pub(crate) fn to_strings(&self) -> Vec<String> {
        self.names
            .iter()
            .map(|name| name.iter().collect())
            .collect()
    }
}

/// The first eight characters of a rule's id as a file name may hold them,
/// trimmed: what a taken stem is followed by.
fn short(id: &str) -> Vec<char> {
    sanitize_filename(&id.chars().take(8).collect::<String>())
        .trim()
        .chars()
        .collect()
}

/// A stem of this run: `stem`, or, when a file of this run already has that
/// name (compared without case: a platform's rule names are not unique),
/// `stem` followed by the first eight characters of the rule's `id`, or by a
/// counter when the id is blank or taken too. Never blank, never starting
/// with a dot or white space (those are dropped; a stem of nothing else is
/// `rule`), never ending in a space. Its lowercase name is added to
/// *written*, so no later stem of the run repeats it. None when no name was
/// free, which no run meets (*written* holds fewer names than the counters
/// tried).
pub(crate) fn claim(stem: &str, id: &str, written: &mut Names) -> Option<String> {
    let chars = stem.chars().collect::<Vec<char>>();
    let (names, stem) = std::mem::take(written).claim_chars(&chars, &short(id));
    *written = names;
    stem.map(String::from_iter)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Debug` lists the names a run holds, in the order they were claimed.
    #[test]
    fn the_names_a_run_holds_print_as_a_list() {
        assert_eq!(format!("{:?}", Names::new()), "[]");
        assert_eq!(
            format!("{:?}", taken(&["beta", "alpha"])),
            r#"["beta", "alpha"]"#
        );
    }

    /// A run that holds the lowercase `names`.
    fn taken(names: &[&str]) -> Names {
        let mut taken = Names::new();
        for name in names {
            let lower = name.to_lowercase();
            assert_eq!(
                claim(&lower, "", &mut taken).as_deref(),
                Some(lower.as_str())
            );
        }
        taken
    }

    /// The stem `claim` gives a rule named `stem` of id `id` in a run that
    /// holds `taken`.
    fn unique_stem(stem: &str, id: &str, mut taken: Names) -> Option<String> {
        claim(stem, id, &mut taken)
    }

    /// A second rule of the same name takes the id's first eight
    /// characters; without an id, a counter, never a trailing space.
    #[test]
    fn a_repeated_file_name_takes_a_suffix_without_a_trailing_space() {
        let stem = |id: &str, names: &[&str]| unique_stem("R - soc", id, taken(names)).unwrap();
        assert_eq!(stem("0123456789", &[]), "R - soc");
        assert_eq!(stem("0123456789", &["r - soc"]), "R - soc 01234567");
        assert_eq!(stem("", &["r - soc"]), "R - soc 2");
        assert_eq!(stem(" ", &["r - soc"]), "R - soc 2");
        assert_eq!(
            stem("01234567", &["r - soc", "r - soc 01234567", "r - soc 2"]),
            "R - soc 3"
        );
        assert_eq!(
            stem("", &["r - soc", "r - soc 2", "r - soc 3", "r - soc 4"]),
            "R - soc 5"
        );
    }

    /// #2660: a stem is never blank and never starts with a dot (a file
    /// `.yaml` or `.hidden.yaml` is hidden on Unix), whatever the name was.
    #[test]
    fn a_stem_is_never_blank_and_never_starts_with_a_dot() {
        let stem =
            |name: &str, id: &str, names: &[&str]| unique_stem(name, id, taken(names)).unwrap();
        assert_eq!(stem(".env - soc", "id", &[]), "env - soc");
        assert_eq!(stem("...x.y", "id", &[]), "x.y");
        assert_eq!(stem("", "id", &[]), "rule");
        assert_eq!(stem("  ", "id", &[]), "rule");
        assert_eq!(stem("..", "id", &[]), "rule");
        assert_eq!(stem(". .", "id", &[]), "rule");
        assert_eq!(stem("..", "0123456789", &["rule"]), "rule 01234567");
    }

    /// The white space the proof names is the white space `str::trim` drops.
    #[test]
    fn the_proved_white_space_is_chars_white_space() {
        for c in (0..=0x10_FFFF).filter_map(char::from_u32) {
            let named = matches!(
                u32::from(c),
                9..=13 | 0x20 | 0x85 | 0xA0 | 0x1680 | 0x2000..=0x200A | 0x2028 | 0x2029
                    | 0x202F | 0x205F | 0x3000
            );
            assert_eq!(c.is_whitespace(), named, "{c:?}");
        }
    }

    /// A run of claims keeps every lowercase name apart, and the case of a
    /// name does not make it another.
    #[test]
    fn a_run_of_claims_never_repeats_a_name_without_case() {
        let mut written = Names::default();
        let mut stems = Vec::new();
        for name in [
            "A", "a", "A", ".a", "É", "é", "", "rule", "Rule", "ǅ", "ǆ", "ΑΣ", "ας",
        ] {
            stems.push(claim(name, "01234567", &mut written).unwrap());
        }
        let mut lower: Vec<String> = stems.iter().map(|s| s.to_lowercase()).collect();
        assert_eq!(lower, written.to_strings());
        lower.sort();
        lower.dedup();
        assert_eq!(lower.len(), stems.len(), "{stems:?}");
    }
}
