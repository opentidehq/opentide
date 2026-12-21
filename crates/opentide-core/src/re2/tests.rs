//! The reader's tests: what Verus does not prove, the refusals (the reader's own choice).

use super::{Dialect, Fault, Refusal, Scripts, property, read, rewrite};

fn exabeam(pattern: &str) -> Result<String, Refusal> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::new();
    rewrite(&chars, Dialect::EXABEAM, &mut out).map(|()| out)
}

fn yaral(pattern: &str) -> Result<String, Refusal> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::new();
    rewrite(&chars, Dialect::YARAL, &mut out).map(|()| out)
}

const TOO_LARGE: Result<String, Refusal> = Err(Refusal::RepetitionTooLarge);

#[track_caller]
fn accepted(pattern: &str) {
    assert_eq!(exabeam(pattern), Ok(pattern.to_owned()), "{pattern}");
}

#[track_caller]
fn refused(pattern: &str) {
    assert_eq!(exabeam(pattern), TOO_LARGE, "{pattern}");
}

#[test]
fn a_lone_count_is_at_most_a_thousand() {
    accepted("a{1000}");
    accepted("(a{1000})");
    refused("a{1001}");
    refused("a{1,1001}");
    refused("(a{1001})");
    refused("(a{1001}){0}");
}

#[test]
fn nested_counts_multiply_to_at_most_a_thousand() {
    accepted("(a{500}){2}");
    refused("(a{500}){3}");
    refused("(a{1000}){2}");
    accepted("((a{10}){10}){10}");
    refused("((a{10}){10}){11}");
    accepted("(a{1}){1000}");
    accepted("(a{2}){500}");
    refused("(a{2}){501}");
    // Lazy counts multiply the same.
    refused("(a{500}){3}?");
    refused("(a{500}?){3}");
    accepted("(a{500}?){2}?");
}

#[test]
fn a_range_multiplies_by_its_largest_count_and_an_open_one_by_its_smallest() {
    refused("(a{2}){2,501}");
    accepted("(a{2}){2,500}");
    refused("(a{2}){501,}");
    accepted("(a{2}){500,}");
    refused("(a{2}){1,501}");
    accepted("(a{501,1000}){1}");
    refused("(a{501,1000}){2}");
}

#[test]
fn a_zero_count_keeps_the_product_it_is_nested_in() {
    accepted("(a{500}){0}");
    // The group still holds 500, and 3 times that passes the bound.
    refused("((a{500}){0}){3}");
    accepted("((a{500}){0}){2}");
    accepted("(a{0}){1000}");
    accepted("a{0}");
    accepted("a{0,0}");
}

#[test]
fn a_group_repeats_its_widest_item() {
    accepted("(a{500}b){2}");
    refused("(a{500}b){3}");
    refused("(a{500}|b){3}");
    accepted("(a{500}|b){2}");
    // The widest stays when a smaller item follows or precedes it.
    accepted("(a{500}|b{2}){2}");
    refused("(a{500}|b{2}){3}");
    refused("(a{2}|b{500}){3}");
    accepted("(a{2}|b{500}){2}");
    refused("(a{500}b{2}){3}");
    refused("(b{2}a{500}){3}");
    // An inner group's widest reaches the group around it, and the outer's own stays.
    accepted("(a{3}(b{500})){2}");
    refused("(a{3}(b{500})){3}");
    refused("(a{500}(b{2})){3}");
    refused("((a{2})(b{500})){3}");
    refused("(x(a{500})y){3}");
    accepted("(x(a{500})y){2}");
    // After an inner group, an outer count multiplies the whole group, not its last item.
    accepted("((a{500})b){2}");
    refused("((a{500})b){3}");
}

#[test]
fn siblings_do_not_multiply() {
    accepted("a{500}b{3}");
    accepted("(a{500})(b{3})");
    accepted("(a{500})b{3}");
    accepted("a{500}(b{3})");
    accepted("a{500}|b{3}");
    accepted("a{500}.{3}");
    accepted("a{500}[x]{3}");
    // A literal `{` is an item of its own: what follows is not nested in the count before it.
    assert_eq!(exabeam("a{500}{{3}").as_deref(), Ok(r"a{500}\{{3}"));
    accepted("(a{500}){2}(b{500}){2}");
    assert!(exabeam(r"a{500}\.{3}").is_ok());
    assert!(exabeam(r"a{500}\d{3}").is_ok());
    assert!(exabeam(r"a{500}\x{41}{3}").is_ok());
}

#[test]
fn a_literal_brace_is_an_item_that_is_no_repetition() {
    for (pattern, written) in [
        ("a{500}{{3}", r"a{500}\{{3}"),
        (r"\*{500}{{3}", r"\x{2A}{500}\{{3}"),
        (r"\p{Greek}{500}{{500}", r"\p{Greek}{500}\{{500}"),
        // The count after the literal is the largest itself, not multiplied by the one before.
        ("a{1000}{{1000}", r"a{1000}\{{1000}"),
        (r"a{500}\{{3}", r"a{500}\x{7B}{3}"),
        ("(a{500}{x){2}", r"(a{500}\{x){2}"),
        ("(a{500}{{2}){2}", r"(a{500}\{{2}){2}"),
    ] {
        assert_eq!(exabeam(pattern).as_deref(), Ok(written), "{pattern}");
    }
    // It resets the product, it does not hide a count that is too large itself, or a group's.
    refused("a{500}{{1001}");
    refused("(a{500}{x){3}");
    refused("(a{500}{{3}){3}");
}

#[test]
fn every_kind_of_group_multiplies() {
    refused("(?:a{500}){3}");
    accepted("(?:a{500}){2}");
    refused("(?P<n>a{500}){3}");
    refused("(?<n>a{500}){3}");
    assert!(exabeam("(?P<n>a{500}){2}").is_ok());
    refused("(?i:a{500}){3}");
    accepted("(?i:a{500}){2}");
    refused("(?i-s:a{500}){3}");
    refused("(?:(?:a{500})){3}");
}

#[test]
fn a_flag_group_without_a_body_is_no_group() {
    accepted("(?i)a{500}");
    accepted("(?i)a{500}b{3}");
    // The flags group opens nothing, so the `)` of an enclosing group still closes that one.
    accepted("((?i)a{500}){2}");
    refused("((?i)a{500}){3}");
    // It is no item either: the count after it still repeats what came before (RE2 refuses
    // it as a repetition of a repetition; the reader leaves that to the product).
    refused("a{500}(?i){3}");
    accepted("a{3}(?i){3}");
}

#[test]
fn escapes_and_classes_hide_parentheses() {
    assert!(exabeam(r"\(a{500}\){3}").is_ok());
    assert!(exabeam(r"\(a{500}\){1000}").is_ok());
    assert_eq!(exabeam(r"\(a{500}\){1001}"), TOO_LARGE);
    assert!(exabeam(r"[(]a{500}[)]{3}").is_ok());
    assert!(exabeam(r"([(]a{500}){2}").is_ok());
    assert_eq!(exabeam(r"([)]a{500}){3}"), TOO_LARGE);
    assert_eq!(exabeam(r"(\)a{500}){3}"), TOO_LARGE);
}

#[test]
fn a_stray_close_is_an_item_of_one() {
    // `[(]` opens nothing, so the `)` closes no group: the reader goes on, with a product of
    // 1 for what follows (RE2 refuses the pattern for the stray `)`, which `regex-syntax`
    // will).
    assert!(exabeam("[(]a{500}){3}").is_ok());
    assert!(exabeam("a{500}){3}").is_ok());
    assert!(exabeam("a{500}){1000}").is_ok());
    assert_eq!(exabeam("a{500}){1001}"), TOO_LARGE);
    assert!(exabeam(")))))").is_ok());
    assert!(exabeam("(((a{500}))){2}").is_ok());
    assert_eq!(exabeam("(((a{500}))){3}"), TOO_LARGE);
    // An unclosed group is read to the end.
    assert!(exabeam("(a{500}").is_ok());
    assert!(exabeam("((a{500}").is_ok());
}

#[test]
fn the_nesting_depth_is_still_refused() {
    assert_eq!(exabeam(&"(".repeat(1001)), Err(Refusal::TooDeep));
    assert!(exabeam(&"(".repeat(1000)).is_ok());
    // Groups that close free their depth, and their pair, for the next.
    assert!(exabeam(&"(a{2})".repeat(2000)).is_ok());
    assert!(exabeam(&format!("{}a{{2}}{}", "(".repeat(900), ")".repeat(900))).is_ok());
}

/// Sigma's reader, which proves the same bound, as the reference: the host knows no script.
struct NoScripts;

impl Scripts for NoScripts {
    fn known(&mut self, _chars: &[char], _from: usize, _to: usize) -> bool {
        false
    }
}

/// `Ok(())` for a pattern Sigma's reader takes, `Err(true)` for one it refuses for the size of
/// a repetition, `Err(false)` for any other fault.
fn strict(pattern: &str) -> Result<(), bool> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::new();
    match read(&chars, &mut NoScripts, &mut out) {
        Ok(()) => Ok(()),
        Err(Fault::RepetitionSize(..)) => Err(true),
        Err(_) => Err(false),
    }
}

/// A small deterministic generator (an LCG), so a failure names its pattern.
struct Rng(u32);

impl Rng {
    fn next(&mut self, below: usize) -> usize {
        self.0 = self.0.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (self.0 >> 16) as usize % below
    }
}

const COUNTS: [&str; 14] = [
    "{0}", "{1}", "{2}", "{3}", "{10}", "{11}", "{500}", "{501}", "{1000}", "{2,501}", "{501,}",
    "{500,}", "{0,3}", "{1,1000}",
];

/// A sequence of items: a letter, or a group of such a sequence (any kind), each item
/// maybe counted, maybe followed by an alternation bar.
fn sequence(rng: &mut Rng, depth: usize, out: &mut String) {
    for k in 0..=rng.next(3) {
        if k > 0 && rng.next(4) == 0 {
            out.push('|');
        }
        if depth > 0 && rng.next(3) == 0 {
            out.push_str(["(", "(?:", "(?i:", "(?P<n>"][rng.next(4)]);
            sequence(rng, depth - 1, out);
            out.push(')');
        } else if rng.next(4) == 0 {
            // An item that is no repetition: a literal `{` (alone, escaped, before a letter) or
            // a class. A count after it counts it alone.
            out.push_str(["{", r"\{", "{x", "[x]"][rng.next(4)]);
        } else {
            out.push('a');
        }
        if rng.next(3) != 0 {
            out.push_str(COUNTS[rng.next(COUNTS.len())]);
            if rng.next(4) == 0 {
                out.push('?');
            }
        }
    }
}

#[test]
fn the_exabeam_reader_refuses_a_product_exactly_when_sigmas_does() {
    let mut rng = Rng(4148);
    let (mut small, mut large) = (0, 0);
    // The same, for the patterns that hold a literal `{` or a class.
    let (mut small_item, mut large_item) = (0, 0);
    for _ in 0..20_000 {
        let mut pattern = String::new();
        sequence(&mut rng, 3, &mut pattern);
        // `(?P<n>` twice is a duplicate name: only the first of each pattern is kept.
        if pattern.matches("(?P<n>").count() > 1 {
            continue;
        }
        let (sigma, kernel) = (strict(&pattern), exabeam(&pattern));
        match (sigma, &kernel) {
            (Ok(()), Ok(_)) => {
                small += 1;
                small_item += usize::from(pattern.contains(['{', '[']) && !pattern.contains("{0"));
            }
            (Err(true), Err(Refusal::RepetitionTooLarge)) => {
                large += 1;
                large_item += usize::from(pattern.contains(['[', 'x']));
            }
            // Another fault (a repetition of a repetition, a count with no argument): the two
            // readers meet it in their own order, which is not what is held here.
            (Err(false), _) => {}
            (sigma, kernel) => panic!("{pattern:?}: Sigma {sigma:?}, Exabeam {kernel:?}"),
        }
    }
    assert!(small > 1_000, "{small}");
    assert!(large > 1_000, "{large}");
    assert!(small_item > 1_000, "{small_item}");
    assert!(large_item > 100, "{large_item}");
}

fn with(pattern: &str, d: Dialect) -> Result<String, Refusal> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::new();
    rewrite(&chars, d, &mut out).map(|()| out)
}

#[test]
fn yaral_reads_the_braces_of_an_escape() {
    for (pattern, written) in [
        (r"\p{L}", r"\p{L}"),
        (r"\P{Greek}", r"\P{Greek}"),
        (r"\x{263a}", r"\x{263a}"),
        (r"[\p{L}]", r"[\p{L}]"),
        (r"a\p{L}{2}", r"a\p{L}{2}"),
        // Without its `}`: not refused here, written as before for `regex-syntax` to refuse.
        (r"\p{L", r"\p\{L"),
        (r"\x{", r"\x\{"),
        (r"\P{", r"\P\{"),
        // Not an escape with braces.
        (r"\p", r"\p"),
        (r"\pL{2}", r"\pL{2}"),
    ] {
        assert_eq!(yaral(pattern).as_deref(), Ok(written), "{pattern}");
    }
}

#[test]
fn exabeam_still_refuses_an_escape_without_its_brace() {
    assert_eq!(exabeam(r"\p{L"), Err(Refusal::MissingBrace));
    assert_eq!(exabeam(r"\x{"), Err(Refusal::MissingBrace));
    assert_eq!(exabeam(r"\P{"), Err(Refusal::MissingBrace));
    assert_eq!(exabeam(r"\p{L}").as_deref(), Ok(r"\p{L}"));
}

#[test]
fn yaral_refuses_a_repetition_of_a_repetition() {
    for (pattern, refusal) in [
        ("a**", Refusal::BadRepetition('*')),
        ("a*+", Refusal::PossessiveQuantifier),
        ("a++", Refusal::PossessiveQuantifier),
        ("a+*", Refusal::BadRepetition('*')),
        ("a{2}{3}", Refusal::BadRepetition('{')),
        ("a{2}*", Refusal::BadRepetition('*')),
        ("a{2}+", Refusal::PossessiveQuantifier),
        ("a*{2}", Refusal::BadRepetition('{')),
        ("a???", Refusal::BadRepetition('?')),
        ("a*??", Refusal::BadRepetition('?')),
        ("a{2}??", Refusal::BadRepetition('?')),
        ("a{2}?{3}", Refusal::BadRepetition('{')),
        ("(a)**", Refusal::BadRepetition('*')),
        ("ab**", Refusal::BadRepetition('*')),
    ] {
        assert_eq!(yaral(pattern), Err(refusal), "{pattern}");
        assert_eq!(exabeam(pattern), Err(refusal), "{pattern}");
    }
}

#[test]
fn yaral_accepts_what_is_not_a_repetition_of_a_repetition() {
    for pattern in [
        "a*?",
        "a+?",
        "a{2}?",
        "a{2,3}?",
        "a??",
        "[a**]",
        "[*+?]",
        "a*]*",
        "a*b*",
        "(a*)*",
        "a*|b*",
        "a{1000}",
        "a{1,1000}",
        "a{2}b{3}",
        r"a*\**",
        "a*[*]",
    ] {
        assert_eq!(yaral(pattern).as_deref(), Ok(pattern), "{pattern}");
    }
}

#[test]
fn yaral_writes_a_brace_that_starts_no_repetition_as_a_literal() {
    assert_eq!(yaral("a{").as_deref(), Ok(r"a\{"));
    assert_eq!(yaral("a*{").as_deref(), Ok(r"a*\{"));
}

#[test]
fn yaral_has_re2s_count_limit() {
    assert_eq!(yaral("a{1000}").as_deref(), Ok("a{1000}"));
    assert_eq!(yaral("a{1001}"), TOO_LARGE);
    assert_eq!(yaral("a{2,1001}"), TOO_LARGE);
    assert_eq!(yaral("a{1001,}"), TOO_LARGE);
    assert_eq!(yaral("a{1,2000}"), TOO_LARGE);
    assert_eq!(yaral("a{1000,}").as_deref(), Ok("a{1000,}"));
    assert_eq!(exabeam("a{1001}"), TOO_LARGE);
    assert_eq!(exabeam("a{1000}").as_deref(), Ok("a{1000}"));
    // A count too large for a `u32` is refused, not a panic.
    assert_eq!(yaral("a{99999999999}"), TOO_LARGE);
}

#[test]
fn yaral_multiplies_nested_counts() {
    for (pattern, ok) in [
        ("(a{500}){2}", true),
        ("(a{500}){3}", false),
        ("((a{10}){10}){10}", true),
        ("((a{10}){10}){11}", false),
        ("(a{500}|b){3}", false),
        ("(a{500}|b){2}", true),
        (r"\(a{500}\){3}", true),
        ("(?:a{500}){3}", false),
        ("(?i)a{500}", true),
        ("(?i:a{500}){3}", false),
        ("(?i:a{500}){2}", true),
        ("(?P<n>a{500}){3}", false),
        ("a{500}b{3}", true),
        ("a{500}{{3}", true),
        ("a{500}[x]{3}", true),
        ("(a{500})(b{3})", true),
        // A stray `)` is an item of one, as in Exabeam.
        ("a{500}){3}", true),
        ("a{500}){1001}", false),
    ] {
        assert_eq!(yaral(pattern).is_ok(), ok, "{pattern}");
        if !ok {
            assert_eq!(yaral(pattern), TOO_LARGE, "{pattern}");
        }
    }
    assert_eq!(yaral("(a{500}){2}").as_deref(), Ok("(a{500}){2}"));
    assert_eq!(yaral(r"\(a{500}\){3}").as_deref(), Ok(r"\(a{500}\){3}"));
    assert_eq!(yaral("a{500}{{3}").as_deref(), Ok(r"a{500}\{{3}"));
}

/// A class hides its parentheses and its counts from the product, as RE2's class does; the `]`
/// that closes it ends the hiding, even where the output's crude class ended earlier.
#[test]
fn yaral_reads_no_group_and_no_count_inside_a_class() {
    // `[(]` opens nothing: the `)` is stray, and what follows counts 1 alone.
    assert_eq!(yaral("[(]a{500}){3}").as_deref(), Ok("[(]a{500}){3}"));
    assert_eq!(yaral("[(]a{500}){1001}"), TOO_LARGE);
    assert_eq!(yaral("([)]a{500}){3}"), TOO_LARGE);
    assert_eq!(yaral("([)]a{500}){2}").as_deref(), Ok("([)]a{500}){2}"));
    // A count inside a class is a character.
    assert_eq!(yaral("[a{1001}]").as_deref(), Ok("[a{1001}]"));
    assert_eq!(yaral("[]{1001}]").as_deref(), Ok("[]{1001}]"));
    assert_eq!(yaral("[]a{500}{3}]").as_deref(), Ok("[]a{500}{3}]"));
    assert_eq!(yaral("([]a{500})]{3}").as_deref(), Ok("([]a{500})]{3}"));
    // The class is an item of one: a count before it is not nested in what follows.
    assert_eq!(yaral("a{500}[x]{3}").as_deref(), Ok("a{500}[x]{3}"));
    assert_eq!(yaral("a{500}]{3}").as_deref(), Ok("a{500}]{3}"));
    assert_eq!(yaral("a{1001}]"), TOO_LARGE);
}

#[test]
fn the_counts_switch_alone_decides_the_limit_and_the_product() {
    let lax = Dialect {
        counts: false,
        ..Dialect::YARAL
    };
    assert_eq!(with("a{1001}", lax).as_deref(), Ok("a{1001}"));
    assert_eq!(with("(a{500}){3}", lax).as_deref(), Ok("(a{500}){3}"));
    // The depth and the group names are not YARA-L's to refuse, with the switch or without.
    assert!(yaral(&"(".repeat(2000)).is_ok());
    assert!(yaral("(?<n>a)(?<n>b)").is_ok());
    assert!(yaral("(?=a)").is_ok());
    assert!(yaral(r"\1").is_ok());
    let no_product = Dialect {
        counts: false,
        ..Dialect::EXABEAM
    };
    assert_eq!(
        with("(a{500}){3}", no_product).as_deref(),
        Ok("(a{500}){3}")
    );
    assert_eq!(with(&"(".repeat(1001), no_product), Err(Refusal::TooDeep));
}

#[test]
fn the_stacked_switch_alone_decides_a_repetition_of_a_repetition() {
    let lax = Dialect {
        stacked: false,
        ..Dialect::YARAL
    };
    assert_eq!(with("a**", lax).as_deref(), Ok("a**"));
    assert_eq!(with("a{2}{3}", lax).as_deref(), Ok("a{2}{3}"));
    assert_eq!(with("a*+", lax).as_deref(), Ok("a*+"));
    // A lazy `?` after a count is not consumed either: it is a plain character.
    assert_eq!(with("a{2}?", lax).as_deref(), Ok("a{2}?"));
    let unbraced = Dialect {
        braced: false,
        ..Dialect::YARAL
    };
    assert_eq!(with(r"\p{L}", unbraced).as_deref(), Ok(r"\p\{L}"));
    assert_eq!(with(r"\x{263a}", unbraced).as_deref(), Ok(r"\x\{263a}"));
}

#[test]
fn exabeam_output_is_unchanged() {
    for (pattern, written) in [
        (r"\p{L}", r"\p{L}"),
        (r"[\p{L}]", r"[\p{L}]"),
        ("a*?", "a*?"),
        ("a{2}?", "a{2}?"),
        ("a*]*", r"a*\x{5D}*"),
        ("[a**]", "[a**]"),
        (r"\x{263a}", r"\x{263a}"),
        ("a{", r"a\{"),
        (r"\.", r"\x{2E}"),
    ] {
        assert_eq!(exabeam(pattern).as_deref(), Ok(written), "{pattern}");
    }
}

/// YARA-L's output tracks classes crudely (any `[` opens one, any `]` closes it), but what it
/// refuses is decided by RE2's class: its end is where RE2's class grammar puts it (a `]` right
/// after `[` or `[^` is a literal, an escape and `[:name:]` are one item each).
#[test]
fn yaral_refuses_a_repetition_of_a_repetition_after_a_class_it_places_as_re2_does() {
    for (pattern, refusal) in [
        ("[a-z]+*", Refusal::BadRepetition('*')),
        ("[a]b**", Refusal::BadRepetition('*')),
        ("[[:alpha:]]**", Refusal::BadRepetition('*')),
        ("[]a]**", Refusal::BadRepetition('*')),
        ("[^]]{2}{3}", Refusal::BadRepetition('{')),
        (r"[\]]**", Refusal::BadRepetition('*')),
        (r"[\p{L}]**", Refusal::BadRepetition('*')),
        ("[a[]**]", Refusal::BadRepetition('*')),
        ("a]**", Refusal::BadRepetition('*')),
        ("a]*+", Refusal::PossessiveQuantifier),
        (r"[\x{41}]*+", Refusal::PossessiveQuantifier),
        ("[a]*?*", Refusal::BadRepetition('*')),
        ("[a]{2}{3}", Refusal::BadRepetition('{')),
        ("[[:alpha:][:digit:]]**", Refusal::BadRepetition('*')),
        ("[[:alpha:]x]**", Refusal::BadRepetition('*')),
        ("[^[:alpha:]]**", Refusal::BadRepetition('*')),
        // A second class after the first.
        ("[a][b]**", Refusal::BadRepetition('*')),
        ("[]a][]b]**", Refusal::BadRepetition('*')),
    ] {
        assert_eq!(yaral(pattern), Err(refusal), "{pattern}");
    }
    // Inside RE2's class nothing repeats anything, whatever a `]` in it looks like.
    for pattern in [
        "[a*]*",
        "[]a]*",
        "[[:alpha:]]*",
        "[]+*]",
        "[^]*+]",
        "[]a**]",
        "[[:alpha:]+*]",
        r"[\]**]",
        r"[\p{L}**]",
        "[]{2}{3}]",
        "[]*{2}+]",
        "[]{2}?*]",
        "[a**",
        "[[:alpha:]*+]*",
        "[[:alpha:]**]",
        "[^]]*",
        "[a]*b*",
        "[a]*?",
        "[]a]{2}",
        "[x{2}{3}]",
    ] {
        assert_eq!(yaral(pattern).as_deref(), Ok(pattern), "{pattern}");
    }
    for pattern in ["[]+*]", "[^]*+]", "[]a**]", "[[:alpha:]+*]"] {
        assert!(exabeam(pattern).is_ok(), "{pattern}");
    }
    // Before any class, and after one the reader has closed, operators are checked as ever.
    for (pattern, refusal) in [
        ("a**[b]", Refusal::BadRepetition('*')),
        ("x{2}{3}[*]", Refusal::BadRepetition('{')),
        ("[a]b*[c]*+", Refusal::PossessiveQuantifier),
    ] {
        assert_eq!(yaral(pattern), Err(refusal), "{pattern}");
    }
}

/// `[:` with no `:]` after it is looked up once, not once per class: a pattern of many of them
/// is read in linear time (this test would not finish otherwise).
#[test]
fn yaral_reads_many_classes_with_an_unfinished_posix_name_in_linear_time() {
    let pattern = "[[:x]".repeat(40_000);
    assert_eq!(yaral(&pattern).as_deref(), Ok(pattern.as_str()));
    let refused = format!("{pattern}**");
    assert_eq!(yaral(&refused), Err(Refusal::BadRepetition('*')));
}

/// A host that knows two scripts.
struct Greek;

impl Scripts for Greek {
    fn known(&mut self, chars: &[char], from: usize, to: usize) -> bool {
        let name: String = chars[from..to].iter().collect();
        name == "Greek" || name == "Latin"
    }
}

#[test]
fn a_property_is_any_a_category_or_a_script_the_host_knows() {
    let known = |name: &str| property(&name.chars().collect::<Vec<_>>(), &mut Greek);
    for name in [
        "Any", "L", "Lu", "Nd", "Zs", "Greek", "Latin", "^Greek", "^L", "^Any",
    ] {
        assert!(known(name), "{name}");
    }
    for name in [
        "",
        "^",
        "^^L",
        "Letter",
        "Alphabetic",
        "sc=Greek",
        "greek",
        "GREEK",
        "any",
        "l",
        "LL",
        "Cyrillic",
        "Old_Italic",
        "X",
        "Greek ",
        " L",
    ] {
        assert!(!known(name), "{name:?}");
    }
}

/// RE2 takes no count with a leading zero: `{01}` is literal text there, so it is neither a
/// repetition of a repetition nor counted; the output still writes it as `regex-syntax` reads it.
#[test]
fn a_count_with_a_leading_zero_is_no_repetition() {
    for pattern in [
        "a{01}+",
        "a*{01}",
        "a{1,01}+",
        "a{00}*",
        "a{0001}{3}",
        "(a{500}){03}",
    ] {
        assert_eq!(yaral(pattern).as_deref(), Ok(pattern), "{pattern}");
        assert_eq!(exabeam(pattern).as_deref(), Ok(pattern), "{pattern}");
    }
    // A zero alone, or after another digit, is a count.
    for (pattern, refusal) in [
        ("a{0}+", Refusal::PossessiveQuantifier),
        // `{01}` is literal text, and `?+` after it is stacked.
        ("a{01}?+", Refusal::PossessiveQuantifier),
        ("a{10}*", Refusal::BadRepetition('*')),
        ("a{1,0}{2}", Refusal::BadRepetition('{')),
        ("a{1,1001}", Refusal::RepetitionTooLarge),
        ("a{1001,}", Refusal::RepetitionTooLarge),
    ] {
        assert_eq!(yaral(pattern), Err(refusal), "{pattern}");
        assert_eq!(exabeam(pattern), Err(refusal), "{pattern}");
    }
}
