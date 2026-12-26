//! [`Draw`]: the choices a generator makes, read from an
//! [`arbitrary::Unstructured`].

use arbitrary::Unstructured;

/// Reads choices from the bytes. None of them fails: with no bytes left a
/// choice takes its first option, `false` or the low end of a range.
pub struct Draw<'u, 'a> {
    u: &'u mut Unstructured<'a>,
}

/// Plain words: a name or a label that every model accepts.
const WORDS: &[&str] = &[
    "alpha",
    "bravo",
    "charlie",
    "delta",
    "echo",
    "foxtrot",
    "golf",
    "hotel",
    "india",
    "juliet",
    "kilo",
    "lima",
    "mike",
    "november",
    "oscar",
    "papa",
    "quebec",
    "romeo",
    "sierra",
    "tango",
    "uniform",
    "victor",
    "whiskey",
    "xray",
    "yankee",
    "zulu",
    "process",
    "login",
    "registry",
    "service",
    "scheduled",
    "task",
    "token",
    "mailbox",
    "rule",
    "audit",
];

/// Free text that is awkward to write in YAML or TOML, for the fields that
/// take any string.
const AWKWARD: &[&str] = &[
    "a: b",
    "# not a comment",
    "- not a list",
    "'single'",
    "\"double\"",
    "yes",
    "null",
    "~",
    "0x1F",
    "1e3",
    "2026-01-01",
    "caf\u{e9}",
    "\u{1F525} fire",
    "tab\there",
    "back\\slash",
    "line one\nline two",
    "trailing space ",
    " leading space",
    "{brace}",
    "[bracket]",
    "&anchor",
    "*alias",
    "!tag",
    "%percent",
    "@at",
    "`tick`",
    "$VAR",
    "${VAR}",
];

impl<'u, 'a> Draw<'u, 'a> {
    /// Draws from `u`.
    pub fn new(u: &'u mut Unstructured<'a>) -> Self {
        Self { u }
    }

    /// The same choices for a generator that takes a [`Draw`] of its own: what it
    /// reads is read here.
    pub fn reborrow(&mut self) -> Draw<'_, 'a> {
        Draw { u: self.u }
    }

    /// The bytes not read yet.
    pub fn remaining(&self) -> usize {
        self.u.len()
    }

    /// The bytes not read yet, the last first. They stay unread: a choice
    /// added to what a generator writes draws from them when the choices made
    /// after it have to read what they read before.
    pub fn unread_from_the_end(&self) -> Vec<u8> {
        let unread = self.u.peek_bytes(self.u.len()).unwrap_or_default();
        unread.iter().rev().copied().collect()
    }

    /// A number in `0..n` (`0` when `n` is `0`).
    pub fn below(&mut self, n: usize) -> usize {
        if n <= 1 {
            return 0;
        }
        self.u.int_in_range(0..=n - 1).unwrap_or(0)
    }

    /// A number in `lo..=hi`.
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        self.u.int_in_range(lo..=hi).unwrap_or(lo)
    }

    /// `true` with probability `numerator / denominator`.
    pub fn chance(&mut self, numerator: u8, denominator: u8) -> bool {
        let denominator = usize::from(denominator);
        // Counted from the top, so that no bytes left is `false`.
        denominator != 0
            && self.below(denominator) >= denominator.saturating_sub(usize::from(numerator))
    }

    /// A fair coin.
    pub fn flip(&mut self) -> bool {
        self.u.arbitrary::<bool>().unwrap_or(false)
    }

    /// One of `items` (the first when there is none left to read).
    ///
    /// # Panics
    ///
    /// If `items` is empty.
    pub fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }

    /// One of `items`, by reference.
    ///
    /// # Panics
    ///
    /// If `items` is empty.
    pub fn pick_ref<'t, T>(&mut self, items: &'t [T]) -> &'t T {
        &items[self.below(items.len())]
    }

    /// A random v4 UUID in the text form models expect.
    pub fn uuid(&mut self) -> String {
        let mut bytes = [0u8; 16];
        let _ = self.u.fill_buffer(&mut bytes);
        if let Some(version) = bytes.get_mut(6) {
            *version = (*version & 0x0f) | 0x40;
        }
        if let Some(variant) = bytes.get_mut(8) {
            *variant = (*variant & 0x3f) | 0x80;
        }
        let hex = bytes.iter().fold(String::new(), |mut hex, byte| {
            hex.push_str(&format!("{byte:02x}"));
            hex
        });
        let part = |from: usize, to: usize| hex.get(from..to).unwrap_or_default();
        format!(
            "{}-{}-{}-{}-{}",
            part(0, 8),
            part(8, 12),
            part(12, 16),
            part(16, 20),
            part(20, 32)
        )
    }

    /// A calendar date, `YYYY-MM-DD`, between 2000 and 2035.
    pub fn date(&mut self) -> String {
        let year = self.range(2000, 2035);
        let month = self.range(1, 12);
        let day = self.range(1, 28);
        format!("{year:04}-{month:02}-{day:02}")
    }

    /// One plain word.
    pub fn word(&mut self) -> &'static str {
        self.pick(WORDS)
    }

    /// A name of one to three words.
    pub fn name(&mut self) -> String {
        let count = 1 + self.below(3);
        (0..count)
            .map(|_| self.word())
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// A slug: lower case words joined by `-`.
    pub fn slug(&mut self) -> String {
        let count = 1 + self.below(3);
        (0..count)
            .map(|_| self.word())
            .collect::<Vec<_>>()
            .join("-")
    }

    /// Free text: a sentence of plain words, or one awkward string.
    pub fn text(&mut self) -> String {
        if self.chance(1, 4) {
            return (*self.pick(AWKWARD)).to_owned();
        }
        let count = 1 + self.below(8);
        let mut text = (0..count)
            .map(|_| self.word())
            .collect::<Vec<_>>()
            .join(" ");
        if self.flip() {
            text.push('.');
        }
        text
    }

    /// Free text that is also a multi-line block now and then.
    pub fn paragraph(&mut self) -> String {
        let lines = 1 + self.below(3);
        let mut text = (0..lines)
            .map(|_| self.text().replace('\n', " "))
            .collect::<Vec<_>>()
            .join("\n");
        if self.flip() {
            text.push('\n');
        }
        text
    }

    /// An `https` URL.
    pub fn url(&mut self) -> String {
        format!("https://{}.example.org/{}", self.word(), self.slug())
    }

    /// How many items a list holds, `0..=max`.
    pub fn count(&mut self, max: usize) -> usize {
        self.below(max + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_empty_input_still_draws_every_kind() {
        let mut u = Unstructured::new(&[]);
        let mut draw = Draw::new(&mut u);
        assert_eq!(draw.below(5), 0);
        assert_eq!(draw.range(3, 9), 3);
        assert!(!draw.chance(1, 2));
        assert_eq!(draw.pick(&[7, 8]), 7);
        assert_eq!(draw.uuid().len(), 36);
        assert_eq!(draw.date(), "2000-01-01");
        assert!(!draw.name().is_empty());
    }

    #[test]
    fn a_uuid_is_version_4_and_lower_case() {
        let mut u = Unstructured::new(&[0xff; 64]);
        let uuid = Draw::new(&mut u).uuid();
        let parts: Vec<&str> = uuid.split('-').collect();
        assert_eq!(
            parts.iter().map(|part| part.len()).collect::<Vec<_>>(),
            [8, 4, 4, 4, 12]
        );
        assert!(parts[2].starts_with('4'));
        assert!(matches!(parts[3].as_bytes()[0], b'8' | b'9' | b'a' | b'b'));
    }

    #[test]
    fn a_date_is_always_a_real_day() {
        for seed in 0..=255u8 {
            let data = [seed; 16];
            let mut u = Unstructured::new(&data);
            let day = Draw::new(&mut u).date();
            assert_eq!(day.len(), 10, "{day}");
        }
    }

    fn seeded(seed: u32) -> Vec<u8> {
        let mut x = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..96)
            .map(|_| {
                x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                x.to_be_bytes()[0]
            })
            .collect()
    }

    fn over_seeds<T>(mut f: impl FnMut(&mut Draw<'_, '_>) -> T) -> Vec<T> {
        let mut all: Vec<T> = (0..300)
            .map(|seed| {
                let data = seeded(seed);
                let mut u = Unstructured::new(&data);
                f(&mut Draw::new(&mut u))
            })
            .collect();
        for data in [&[][..], &[0xff; 96][..]] {
            let mut u = Unstructured::new(data);
            all.push(f(&mut Draw::new(&mut u)));
        }
        all
    }

    #[test]
    fn remaining_counts_the_bytes_not_read_yet() {
        let mut u = Unstructured::new(&[0xff; 10]);
        let mut draw = Draw::new(&mut u);
        assert_eq!(draw.remaining(), 10);
        let _ = draw.flip();
        assert_eq!(draw.remaining(), 9);
        let _ = draw.uuid();
        assert_eq!(draw.remaining(), 0);
    }

    #[test]
    fn a_range_reaches_both_ends_and_a_flat_one_is_its_low_end() {
        let mut u = Unstructured::new(&[6; 8]);
        assert_eq!(Draw::new(&mut u).range(3, 9), 9);
        let mut u = Unstructured::new(&[0; 8]);
        assert_eq!(Draw::new(&mut u).range(3, 9), 3);
        let mut u = Unstructured::new(&[0xff; 8]);
        assert_eq!(Draw::new(&mut u).range(5, 5), 5);
        let mut u = Unstructured::new(&[0xff; 8]);
        assert_eq!(Draw::new(&mut u).range(9, 3), 9);
    }

    #[test]
    fn a_flip_reads_a_byte_and_with_none_left_is_false() {
        let mut u = Unstructured::new(&[1, 0]);
        let mut draw = Draw::new(&mut u);
        assert!(draw.flip());
        assert!(!draw.flip());
        let mut u = Unstructured::new(&[]);
        assert!(!Draw::new(&mut u).flip());
    }

    #[test]
    fn a_count_reaches_its_maximum_and_a_zero_maximum_is_zero() {
        let mut u = Unstructured::new(&[0xff; 8]);
        assert_eq!(Draw::new(&mut u).count(3), 3);
        let mut u = Unstructured::new(&[0xff; 8]);
        assert_eq!(Draw::new(&mut u).count(0), 0);
        let mut u = Unstructured::new(&[]);
        assert_eq!(Draw::new(&mut u).count(3), 0);
        let seen: std::collections::BTreeSet<usize> =
            over_seeds(|d| d.count(3)).into_iter().collect();
        assert_eq!(seen, [0, 1, 2, 3].into());
    }

    #[test]
    fn words_names_and_slugs_are_made_of_the_plain_words() {
        for word in over_seeds(|d| d.word()) {
            assert!(WORDS.contains(&word), "{word}");
        }
        let names = over_seeds(|d| d.name());
        for name in &names {
            assert!(name.split(' ').all(|w| WORDS.contains(&w)), "{name}");
        }
        let lengths: std::collections::BTreeSet<usize> =
            names.iter().map(|n| n.split(' ').count()).collect();
        assert_eq!(lengths, [1, 2, 3].into());
        let slugs = over_seeds(|d| d.slug());
        for slug in &slugs {
            assert!(slug.split('-').all(|w| WORDS.contains(&w)), "{slug}");
        }
        let lengths: std::collections::BTreeSet<usize> =
            slugs.iter().map(|s| s.split('-').count()).collect();
        assert_eq!(lengths, [1, 2, 3].into());
    }

    #[test]
    fn a_paragraph_is_one_to_three_lines_of_text_and_sometimes_ends_in_a_line_feed() {
        let paragraphs = over_seeds(|d| d.paragraph());
        let mut line_counts = std::collections::BTreeSet::new();
        let mut ends = (false, false);
        for paragraph in &paragraphs {
            let body = paragraph.strip_suffix('\n').unwrap_or(paragraph);
            assert!(!body.is_empty(), "{paragraph:?}");
            let lines: Vec<&str> = body.split('\n').collect();
            assert!(lines.iter().all(|line| !line.is_empty()), "{paragraph:?}");
            line_counts.insert(lines.len());
            if paragraph.ends_with('\n') {
                ends.0 = true;
            } else {
                ends.1 = true;
            }
        }
        assert_eq!(line_counts, [1, 2, 3].into());
        assert_eq!(ends, (true, true));
    }

    #[test]
    fn the_unread_bytes_are_given_last_first_and_stay_unread() {
        let data = [1, 2, 3, 4];
        let mut u = Unstructured::new(&data);
        let mut draw = Draw::new(&mut u);
        draw.flip();
        assert_eq!(draw.unread_from_the_end(), [4, 3, 2]);
        assert_eq!(draw.remaining(), 3);
    }
}
