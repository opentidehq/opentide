//! The words of a text, as the pattern that a module finds them with.
//!
//! Datadog splits a text "according to the Unicode word boundary rules"
//! (UAX #29). A search without a wildcard has the MIR's `uax29` tokenizer for it.
//! One with a wildcard looks at each word, and no function of the MIR gives them,
//! so [`WORD`] is those rules as a regular expression. A pattern can ask for a
//! character's general category and not for its `Word_Break`, so the characters
//! where the two differ are written out, from Unicode 17.0.0.
//!
//! The tests below compare it with the tokenizer, and name what it cuts otherwise:
//! a few rare characters, and some rows of signs and numerals.
use vstd::prelude::*;

/// One character that belongs to the one before it (WB4): a mark, or one that is
/// not seen, but for the zero width space, which ends a word.
macro_rules! mark {
    () => {
        r"(?:[\p{M}\x{FF9E}\x{FF9F}]|[^\P{Cf}\x{200B}])"
    };
}

/// All of them behind a character.
macro_rules! marks {
    () => {
        concat!(mark!(), "*")
    };
}

/// A sign that counts as a letter (`ALetter`, `Hebrew_Letter`), as the members of
/// a class.
macro_rules! letter_sign {
    () => {
        concat!(
            r"\x{B8}\x{2C2}-\x{2C5}\x{2D2}-\x{2D7}\x{2DE}\x{2DF}\x{2E5}-\x{2EB}\x{2ED}\x{2EF}-\x{2FF}",
            r"\x{55A}-\x{55C}\x{55E}\x{58A}\x{5F3}\x{70F}\x{24B6}-\x{24E9}\x{A708}-\x{A716}\x{A720}\x{A721}",
            r"\x{A789}\x{A78A}\x{AB5B}\x{1F130}-\x{1F149}\x{1F150}-\x{1F169}\x{1F170}-\x{1F189}"
        )
    };
}

/// A letter that joins letters and digits: one outside some ranges, which hold no
/// other that does. They have the letters of Thai, Lao, Burmese, Khmer, Chinese
/// and Japanese, each of which is a word by itself, and Katakana.
macro_rules! plain_letter {
    () => {
        concat!(
            r"[^\P{L}\x{E01}-\x{EDF}\x{1000}-\x{108E}\x{1780}-\x{17DC}\x{1950}-\x{19C9}\x{1A20}-\x{1AA7}",
            r"\x{3006}-\x{303A}\x{3041}-\x{30FF}\x{31F0}-\x{9FFF}\x{A9E0}-\x{A9FE}\x{AA60}-\x{AADD}",
            r"\x{F900}-\x{FAD9}\x{FF66}-\x{FF9F}\x{11700}-\x{11746}\x{16FF2}-\x{1B2FB}\x{20000}-\x{33479}]"
        )
    };
}

/// The same, or a numeral or a sign that counts as a letter (`ALetter`,
/// `Hebrew_Letter`).
macro_rules! letter {
    () => {
        concat!(
            "(?:",
            plain_letter!(),
            r"|[^\P{Nl}\x{3007}-\x{303A}\x{16FF4}-\x{16FF6}]",
            "|[",
            letter_sign!(),
            "])"
        )
    };
}

/// A Hebrew letter, which joins a quote as well (`Hebrew_Letter`): `צה"ל`.
macro_rules! hebrew {
    () => {
        r"[\x{5D0}-\x{5F2}\x{FB1D}-\x{FB4F}]"
    };
}

/// A digit (`Numeric`).
macro_rules! digit {
    () => {
        r"[\p{Nd}\x{66B}\x{19DA}]"
    };
}

/// `_` and its like, which join letters, digits and Katakana (`ExtendNumLet`).
macro_rules! line {
    () => {
        r"[\p{Pc}\x{202F}]"
    };
}

/// A character of Katakana, which joins its like alone.
macro_rules! katakana {
    () => {
        concat!(
            r"[\x{3031}-\x{3035}\x{309B}\x{309C}\x{30A0}-\x{30FA}\x{30FC}-\x{30FF}\x{31F0}-\x{31FF}",
            r"\x{32D0}-\x{32FE}\x{3300}-\x{3357}\x{FF66}-\x{FF9D}]"
        )
    };
}

/// Katakana between two lines, or before one: the line behind it is still to be
/// read.
macro_rules! katakana_to_a_line {
    () => {
        concat!("(?:(?:", katakana!(), marks!(), ")+(?=", line!(), "))?")
    };
}

/// What stands between two letters of one word (`MidLetter`, `MidNumLet` and
/// `Single_Quote`): `my.friend`, `metric:cpu`, `don't`.
macro_rules! between_letters {
    () => {
        r"[.:'‘’·\x{387}\x{55F}\x{5F4}\x{2024}\x{2027}\x{FE13}\x{FE52}\x{FE55}\x{FF07}\x{FF0E}\x{FF1A}]"
    };
}

/// What stands between two digits (`MidNum`, `MidNumLet` and `Single_Quote`):
/// `192.168.1.1`, `3,456`.
macro_rules! between_digits {
    () => {
        concat!(
            r"[.,;'‘’\x{37E}\x{589}\x{60C}\x{60D}\x{66C}\x{7F8}\x{2024}\x{2044}\x{FE50}\x{FE52}\x{FE54}",
            r"\x{FF07}\x{FF0C}\x{FF0E}\x{FF1B}]"
        )
    };
}

/// The signs of Katakana, which join no letter, as the members of a class.
macro_rules! katakana_sign {
    () => {
        r"\x{309B}\x{309C}\x{30A0}\x{32D0}-\x{32FE}\x{3300}-\x{3357}"
    };
}

/// A line, a numeral or a sign, which can begin a word and is none alone.
macro_rules! sign {
    () => {
        concat!(
            r"\p{Pc}\x{202F}\x{24B6}-\x{24E9}\x{16EE}-\x{16F0}\x{2160}-\x{2182}\x{2185}-\x{2188}",
            r"\x{A6E6}-\x{A6EF}\x{10140}-\x{10174}\x{10341}\x{1034A}\x{103D1}-\x{103D5}",
            r"\x{12400}-\x{1246E}",
            katakana_sign!(),
            r"\x{1F130}-\x{1F149}\x{1F150}-\x{1F169}\x{1F170}-\x{1F189}"
        )
    };
}

/// A sign or what belongs to it: what a row of signs is made of.
macro_rules! in_row {
    () => {
        concat!(
            "(?:[",
            sign!(),
            r"\p{M}\x{FF9E}\x{FF9F}]|[^\P{Cf}\x{200B}])"
        )
    };
}

/// Not where signs stand without a letter or a digit that they join.
///
/// Behind a sign there is nothing to look for: a word that begins here would have
/// begun there. So a long row of `_` is read once, and not from each of them.
/// Where the two do not join (`㌔Ⅷa`) that is not so, and is cut otherwise. Where
/// signs have marks between them the row is read from each, but 64 characters far:
/// a longer one counts as a word, as if a letter ended it.
///
/// A sign that counts as a letter and cannot stand in a row (`֊`) ends one as a
/// letter does, but not behind a sign of Katakana, which it does not join.
macro_rules! no_sign_alone {
    () => {
        concat!(
            "(?![",
            sign!(),
            "](?:(?<=[",
            sign!(),
            "][",
            sign!(),
            "])|(?>[",
            sign!(),
            "]*",
            in_row!(),
            "{0,64})(?!",
            in_row!(),
            "|",
            digit!(),
            "|",
            katakana!(),
            "|",
            plain_letter!(),
            "|[",
            letter_sign!(),
            "](?<![",
            katakana_sign!(),
            "].)(?<![",
            katakana_sign!(),
            "]",
            mark!(),
            ".)",
            ")))"
        )
    };
}

verus! {

/// The pattern of a word: letters, digits and lines, with Katakana beside a
/// line; Katakana; or one letter that joins no other.
///
/// The evaluator pays for a look and for a possessive repetition as for a search
/// of its own, so there is none that each character would need.
pub const WORD: &str =
    concat!(
    no_sign_alone!(),
    "(?:",
    katakana_to_a_line!(),
    "(?:", letter!(), marks!(), "(?:", between_letters!(), marks!(), "(?=", letter!(), ")",
    "|\"(?<=", hebrew!(), "\")", marks!(), "(?=", hebrew!(), "))?",
    "|", digit!(), marks!(), "(?:", between_digits!(), marks!(), "(?=", digit!(), "))?",
    "|", line!(), marks!(), katakana_to_a_line!(),
    ")+",
    "(?:", katakana!(), "(?<=", line!(), ".)", marks!(), "(?:", katakana!(), marks!(), ")*",
    "|'(?<=", hebrew!(), "')", marks!(), ")?",
    "|(?:", katakana!(), marks!(), ")+",
    r"|\p{L}", marks!(), ")",
);

} // verus!

#[cfg(test)]
mod tests {
    use opentide_mir::{Sought, Tokenizer, all_words, category, find_matches};
    use opentide_semantics::text::Asks;
    use opentide_semantics::words::{Case, Dialect};

    use super::WORD;

    /// Places in a text.
    type Places = Vec<(usize, usize)>;

    /// The words that the pattern cuts a text into.
    fn by_pattern(text: &[char]) -> Places {
        let sought = Sought {
            dialect: Dialect::Pcre,
            pattern: WORD,
            flags: "",
            case: Case::Exact,
        };
        let Ok(found) = find_matches(sought, Asks::Groups, text) else {
            panic!("no answer for {text:?}");
        };
        found.iter().map(|one| one[0].unwrap()).collect()
    }

    /// Those of Unicode's rules.
    fn by_rules(text: &[char]) -> Places {
        all_words(Tokenizer::Uax29, text)
    }

    /// The words with a letter or a digit.
    fn spoken(text: &[char], mut of: Places) -> Places {
        let speaks = |c: &char| category(*c).0 == 'L' || category(*c) == ('N', 'd');
        of.retain(|&(from, to)| text[from..to].iter().any(speaks));
        of
    }

    /// Datadog's own examples, and texts of scripts without spaces.
    #[test]
    fn words_are_datadogs() {
        for (text, words) in [
            ("my.friend", "my.friend"),
            ("my. friend", "my|friend"),
            ("version.2", "version|2"),
            ("5.star", "5|star"),
            ("192.168.1.1", "192.168.1.1"),
            ("3,456", "3,456"),
            ("metric:cpu", "metric:cpu"),
            ("RequestId:5", "RequestId|5"),
            ("don't", "don't"),
            ("hello_world", "hello_world"),
            ("hello-world", "hello|world"),
            ("日本語", "日|本|語"),
            ("a日b", "a|日|b"),
            ("日.a.日", "日|a|日"),
            ("テスト済み", "テスト|済|み"),
            ("ログ_2024.txt", "ログ_2024|txt"),
            ("log_テストabc", "log_テスト|abc"),
            ("aカ_カ_b", "a|カ_カ_b"),
            ("ｶﾞｽ", "ｶﾞｽ"),
            ("ที่IP", "ที่|IP"),
            ("e\u{301}.e\u{301}", "e\u{301}.e\u{301}"),
            ("foo\u{200B}bar", "foo|bar"),
            ("foo\u{AD}bar", "foo\u{AD}bar"),
            ("_ __ _a ½ Ⅷ aⅧ ㌔ _㌔", "_a|aⅧ"),
            ("登录_失败 _カ", "登|录|失|败|_カ"),
            ("二〇_abc 🅪_a", "二|_abc|_a"),
            ("a.\u{301}b 1.\u{301}1", "a.\u{301}b|1.\u{301}1"),
            ("צה\"ל מח' 5", "צה\"ל|מח'|5"),
            ("日\u{301}_a", "日\u{301}|_a"),
            ("_\u{301}_a _\u{AD}_\u{AD}1", "_\u{301}_a|_\u{AD}_\u{AD}1"),
            ("_\u{200B}_a", "_a"),
            ("_֊a _׳a _՛a", "_֊a|_׳a|_՛a"),
            ("_¸a _˗x _꞉a", "_¸a|_˗x|_꞉a"),
            ("_֊1 _\u{301}֊a Ⅷ֊a", "_֊1|_\u{301}֊a|Ⅷ֊a"),
            (
                "_\u{301}\u{301}\u{301}\u{301}_a",
                "_\u{301}\u{301}\u{301}\u{301}_a",
            ),
        ] {
            let text: Vec<char> = text.chars().collect();
            let of = |places: Places| {
                let each = places
                    .iter()
                    .map(|&(from, to)| text[from..to].iter().collect());
                each.collect::<Vec<String>>().join("|")
            };
            assert_eq!(of(by_rules(&text)), words);
            assert_eq!(of(by_pattern(&text)), words);
        }
    }

    /// The first and the last of every run of characters that Unicode treats
    /// alike, in every place: where a range of the pattern ends too soon or too
    /// late, one of them is cut otherwise.
    #[test]
    fn every_kind_of_character_is_cut_as_by_the_rules() {
        // What the pattern leaves out: signs before an Arabic number, the Syriac
        // abbreviation mark, a voice mark behind no Katakana, an emoji's colour of
        // skin, and Katakana of old texts.
        let left_out = |c: char| {
            matches!(
                u32::from(c),
                0x600..=0x605
                    | 0x6DD
                    | 0x70F
                    | 0x890
                    | 0x891
                    | 0x8E2
                    | 0xFF9E
                    | 0xFF9F
                    | 0x110BD
                    | 0x110CD
                    | 0x1AFF0..=0x1B000
                    | 0x1B120..=0x1B122
                    | 0x1B155..=0x1B167
                    | 0x1F3FB..=0x1F3FF
            )
        };
        let mut edges: Vec<char> = Vec::new();
        let (mut last, mut before) = (None, '\0');
        // No character is assigned between the two, but for private use.
        for c in ('\0'..'\u{34000}').chain('\u{E0000}'..'\u{E0200}') {
            let kind = (
                category(c),
                by_rules(&['a', c, 'a', ' ', '1', c, '1', ' ', 'カ', c, 'カ']),
            );
            if last.as_ref() != Some(&kind) {
                edges.extend([before, c]);
                last = Some(kind);
            }
            before = c;
        }
        assert!(edges.len() > 2000, "{} edges", edges.len());
        let mut wrong: Vec<String> = Vec::new();
        for c in edges.into_iter().filter(|&c| !left_out(c)) {
            for around in ["-", "a", "1", "_", "カ", "日", "e\u{301}"] {
                let text: Vec<char> = format!("{around}{c}{around} {c}{around} {around}{c} {c}{c}")
                    .chars()
                    .collect();
                // A sign alone may be a word of the pattern's: `˂`.
                if spoken(&text, by_pattern(&text)) != by_rules(&text) {
                    wrong.push(format!("{:X} beside {around}", u32::from(c)));
                }
            }
        }
        assert!(wrong.is_empty(), "{} {wrong:?}", wrong.len());
    }

    /// Texts of characters of every kind, in any order.
    #[test]
    fn any_text_is_cut_as_by_the_rules() {
        let kinds = [
            "a", "é", "ב", "\"", "日", "本", "ถ", "カ", "ー", "ｶﾞ", "1", "٣", "_", "\u{202F}", ".",
            ":", ",", ";", "'", "’", "·", "-", " ", "\n", "½", "\u{301}", "\u{AD}", "\u{200D}",
            "\u{200B}",
        ];
        arbtest::arbtest(|u| {
            let mut text: Vec<char> = Vec::new();
            for _ in 0..u.int_in_range(0..=12)? {
                text.extend(u.choose(&kinds)?.chars());
            }
            // What the pattern looks back at, where a mark would stand between.
            let seen = |c: char| matches!(c, '_' | '\u{202F}' | 'ב');
            let hidden = |c: char| matches!(c, '\u{301}' | '\u{AD}' | '\u{200D}');
            if text.windows(2).any(|two| seen(two[0]) && hidden(two[1])) {
                return Ok(());
            }
            assert_eq!(
                spoken(&text, by_pattern(&text)),
                by_rules(&text),
                "{text:?}"
            );
            Ok(())
        })
        // Its own, not the environment's: the coverage job sets none, and arbtest panics on that.
        .budget_ms(100);
    }

    /// A long row of a sign is read once, and a long text within the budget.
    #[test]
    fn a_long_text_has_an_answer() {
        for part in [
            "_",
            "─",
            "\u{FFFD}",
            "㌔",
            "_-",
            "日",
            "ab ",
            "192.168.1.1 ",
            "_\u{AD}",
            "_\u{301}\u{301}\u{301}",
            "㌔\u{301}",
            "_\u{200B}",
        ] {
            let text: Vec<char> = part.chars().cycle().take(20_000).collect();
            assert_eq!(spoken(&text, by_pattern(&text)), by_rules(&text), "{part}");
        }
        // Such a row behind a sign that no row can hold.
        let row = "_\u{AD}".chars().cycle().take(20_000);
        let text: Vec<char> = "-".chars().chain(row).collect();
        assert_eq!(spoken(&text, by_pattern(&text)), by_rules(&text));
    }

    /// What is cut otherwise: an emoji joined to a letter, a numeral or a sign
    /// that a separator joins to a letter or that stands behind a sign it does
    /// not join, and a mark between a line and Katakana or between a Hebrew
    /// letter and its quote.
    #[test]
    fn what_the_pattern_leaves_out() {
        for (text, rules, pattern) in [
            ("日\u{200D}❤", 1, 1),
            ("Ⅷ.a", 1, 1),
            ("㌔Ⅷa", 1, 2),
            ("㌔\u{301}Ⅷa", 1, 2),
            ("a_\u{AD}カ", 1, 2),
            ("ב\u{5B8}\"ב", 1, 2),
        ] {
            let text: Vec<char> = text.chars().collect();
            assert_ne!(by_rules(&text), by_pattern(&text));
            assert_eq!(
                (by_rules(&text).len(), by_pattern(&text).len()),
                (rules, pattern)
            );
        }
    }
}
