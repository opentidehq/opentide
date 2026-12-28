//! How a search cuts a text into words: what a word of an event is, by what is looked for.
//!
//! These are Splunk's rules as Splunk Enterprise 10.6.1 was measured to follow them (profile,
//! "words"; #5529 of opentidehq/opentide), written as the module's own tokenizers: "a `pcre`
//! pattern of one word". The lowering gives them to the module, and the written meaning
//! (`meaning::terms`) reads the same ones. So no proof says that they are Splunk's: the measured
//! cases do (`tests/cases/spl.json`, `word:` and `words:`). Where they are known to differ, at a
//! percent code or a `--` right at the edge of what is looked for, is in #5632.
use vstd::prelude::*;

verus! {

/// Words with a breaker between them, a phrase: the text is compared, where a code such as `%20`
/// is no more than its characters. `cmd.exe` is not in `%20cmd.exe`.
pub const WRITTEN: &str = "[0-9A-Za-z^`~]+";

/// One word: the index has it, where a code parts words. `b` is in `a%20b`, and `20b` is not.
pub const INDEXED: &str =
    "(?i:%2520|%2526|%20|%21|%26|%28|%29|%2b|%2c|%3a|%3b|%3d|%5b|%5d|%7c|%0a)|[0-9A-Za-z^`~]+";

/// `TERM(x)` with a minor breaker: what stands between two major breakers. A word right after a
/// code is glued to it, as the text is compared too.
pub const TERM: &str =
    "(?:(?i:%2520|%2526|%20|%21|%26|%28|%29|%2b|%2c|%3a|%3b|%3d|%5b|%5d|%7c|%0a)(?=[0-9A-Za-z^`~]))?(?:(?!(?i:%2520|%2526|%20|%21|%26|%28|%29|%2b|%2c|%3a|%3b|%3d|%5b|%5d|%7c|%0a)|--)[0-9A-Za-z^`~/:=@.$#%\\\\_-])+|(?i:%2520|%2526|%20|%21|%26|%28|%29|%2b|%2c|%3a|%3b|%3d|%5b|%5d|%7c|%0a)|--";

/// What the module calls them.
pub const WRITTEN_NAME: &str = "spl::word";

/// The same of [`INDEXED`].
pub const INDEXED_NAME: &str = "spl::indexed";

/// The same of [`TERM`].
pub const TERM_NAME: &str = "spl::term";

/// A character that is no breaker: a letter, a digit, `^`, `` ` `` or `~`.
pub open spec fn word_mark(c: char) -> bool {
    ||| 'a' <= c && c <= 'z'
    ||| 'A' <= c && c <= 'Z'
    ||| '0' <= c && c <= '9'
    ||| c == '^' || c == '`' || c == '~'
}

/// A minor breaker of segmenters.conf: `/ : = @ . - $ # % \ _`. Every other character that is
/// no [`word_mark`] is a major one.
pub open spec fn minor_mark(c: char) -> bool {
    ||| c == '/' || c == ':' || c == '=' || c == '@' || c == '.' || c == '-' || c == '$'
    ||| c == '#' || c == '%' || c == '\\' || c == '_'
}

} // verus!
