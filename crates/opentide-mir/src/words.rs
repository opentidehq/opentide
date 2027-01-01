//! The words a module's options take, read from the JSON of a module.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::form::word_of;
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use opentide_semantics::words::{
    Algorithm, As, BoxRows, Case, Clash, Clock, DateCount, DatePart, DateUnit, Depends, Dialect,
    Dir, DropKeep, Edge, Edges, Elements, Fraction, Grammar, Half, JoinKind, KeepTies, Kind,
    ListKey, Maps, Method, MissingKey, Negative, NoMatch, OfOne, OnEmpty, OnFail, OnFailure,
    OnUrlFail, Over, PastApply, PastCap, PastGroups, PastKeep, PastLength, PickKind, Place, Plus,
    Quantor, Quotient, Repeats, Span, StepTies, TextSide, TextUnit, TriggerOp, Unit, Whole,
    Wildcards, Word, WordPart,
};

#[cfg(verus_keep_ghost)]
use crate::json::json;
use crate::json::{Json, Kind as Is};
#[cfg(verus_keep_ghost)]
use crate::shape::{lemma_inside, sound};

/// A word of an option.
#[verus_verify]
pub trait Worded: Word + Copy {
    /// The word that a JSON value writes.
    #[verus_spec(r =>
        requires
            sound(*j),
        ensures
            r == word_of::<Self>(json(*j)),
    )]
    fn read(j: &Json) -> Option<Self>;
}

/// The words of a type, each with its text.
macro_rules! worded {
    ($of:ident: $($word:ident $text:literal),+) => {
        #[verus_verify]
        impl Worded for $of {
            #[verus_spec]
            fn read(j: &Json) -> Option<Self> {
                proof! {
                    $(reveal_strlit($text);)+
                    $(assert($of::$word.word() == Value::Str($text@));)+
                    assert forall|a: $of, b: $of| #[trigger] a.word() == #[trigger] b.word() implies a == b by {}
                    assert forall|a: $of| #[trigger] a.word() is Str by {}
                }
                let Is::Str(text) = &j.kind else {
                    return None;
                };
                let text = text.as_str();
                $(
                    if text == $text {
                        return Some($of::$word);
                    }
                )+
                None
            }
        }
    };
}

#[verus_verify]
impl Worded for bool {
    #[verus_spec]
    fn read(j: &Json) -> Option<Self> {
        match j.kind {
            Is::Bool(b) => {
                proof! { assert(b.word() == Value::Bool(b)); }
                Some(b)
            }
            _ => None,
        }
    }
}

#[verus_verify]
impl Worded for Truth {
    #[verus_spec]
    fn read(j: &Json) -> Option<Self> {
        proof! {
            assert(Truth::True.word() == Value::Bool(true));
            assert(Truth::False.word() == Value::Bool(false));
            assert(Truth::Unknown.word() == Value::Str("unknown"@));
            assert forall|a: Truth, b: Truth| #[trigger] a.word() == #[trigger] b.word() implies a == b by {}
            assert forall|a: Truth| #[trigger] a.word() is Str || a.word() is Bool by {}
        }
        match &j.kind {
            Is::Bool(true) => Some(Truth::True),
            Is::Bool(false) => Some(Truth::False),
            Is::Str(text) if text.as_str() == "unknown" => Some(Truth::Unknown),
            _ => None,
        }
    }
}

#[verus_verify]
impl Worded for OfOne {
    #[verus_spec]
    fn read(j: &Json) -> Option<Self> {
        proof! {
            lemma_inside(*j);
            assert(OfOne::Missing.word() == Value::Str("missing"@));
            assert(OfOne::Zero.word() == Value::Int(0));
            assert forall|a: OfOne, b: OfOne| #[trigger] a.word() == #[trigger] b.word() implies a == b by {}
            assert forall|a: OfOne| #[trigger] a.word() is Str || a.word() is Int by {}
        }
        match &j.kind {
            Is::Int(0) => Some(OfOne::Zero),
            Is::Str(text) if text.as_str() == "missing" => Some(OfOne::Missing),
            _ => None,
        }
    }
}

worded!(MissingKey: Same "same", Drop "drop", Alone "alone");
worded!(ListKey: Whole "whole", Missing "missing", Each "each", Every "every");
worded!(Grammar: Cron "cron", Quartz "quartz", Rrule "rrule");
worded!(Edges: Closed "[]", RightOpen "[)", LeftOpen "(]", Open "()");
worded!(Clock: Time "time", Arrived "arrived");
worded!(Dir: Asc "asc", Desc "desc");
worded!(Place: First "first", Last "last");
worded!(DropKeep: Drop "drop", Keep "keep");
worded!(Maps: One "one", Entries "entries");
worded!(PastGroups: Whole "whole", Partial "partial");
worded!(OnEmpty: Row "row", None "none");
worded!(Edge: Stays "stays", Splits "splits");
worded!(KeepTies: Pick "pick", All "all");
worded!(PastKeep: Cut "cut", Fail "fail", Off "off");
worded!(PastApply: Cut "cut", Fail "fail");
worded!(Clash: Left "left", Right "right");
worded!(StepTies: Apart "apart", Together "together", Pick "pick");
worded!(PickKind: Every "every", One "one", Pending "pending");
worded!(Over: Sample "sample", Population "population");
worded!(Method: Nearest "nearest", Linear "linear");
worded!(Quantor: Any "any", All "all");
worded!(Span: Whole "whole", Part "part");
worded!(Wildcards: StarMark "*?", Star "*", Sql "%_");
worded!(Dialect: Re2 "re2", Pcre "pcre", Java "java", Lucene "lucene", Rust "rust", Oniguruma "oniguruma", Kusto "kusto");
worded!(WordPart: Whole "whole", Prefix "prefix", Suffix "suffix", Phrase "phrase", AllWords "all_words");
worded!(Case: Exact "exact", Ascii "ascii", Simple "simple", Full "full");
worded!(As: Number "number", Str "string", Bool "bool", Time "time", Ip "ip", Auto "auto");
worded!(Elements: Any "any", All "all", Single "single", Whole "whole");
worded!(PastCap: Drop "drop", Rest "rest", All "all", Fold "fold");
worded!(TextUnit: Byte "byte", Utf16 "utf16", Char "char");
worded!(TextSide: Both "both", Start "start", End "end");
worded!(NoMatch: Missing "missing", Empty "empty");
worded!(PastLength: Cut "cut", Missing "missing");
worded!(OnFail: Missing "missing", Error "error");
worded!(OnUrlFail: Missing "missing", Error "error", Keep "keep");
worded!(Fraction: Cut "cut", Floor "floor", Round "round", Missing "missing");
worded!(Quotient: Real "real", Truncate "truncate", Floor "floor");
worded!(Whole: Truncate "truncate", Floor "floor");
worded!(Half: Away "away", Even "even", Up "up");
worded!(Plus: Keep "keep", Space "space");
worded!(JoinKind: Inner "inner", Left "left", Right "right", Full "full", Semi "semi", Anti "anti");
worded!(BoxRows: Each "each", Some "some", Any "any");
worded!(Depends: Args "args", Group "group", Table "table", Outside "outside");
worded!(Repeats: Always "always", Run "run", Never "never");
worded!(OnFailure: Missing "missing", Drop "drop", Fail "fail");
worded!(Unit: Run "run", Row "row", Event "event", Group "group");
worded!(TriggerOp: Gt "gt", Ge "ge", Lt "lt", Le "le", Eq "eq", Ne "ne");
worded!(Kind: Bool "bool", Int "int", Real "real", Str "string", Time "time", Duration "duration", Ip "ip", List "list", Map "map");
worded!(DateUnit: Second "second", Minute "minute", Hour "hour", Day "day", Week "week", Month "month", Year "year");
worded!(DateCount: Elapsed "elapsed", Boundaries "boundaries");
worded!(DatePart: Year "year", Month "month", Day "day", Hour "hour", Minute "minute", Second "second", Weekday "weekday", Yearday "yearday");
worded!(Negative: Sign "sign", Complement32 "complement_32", Complement64 "complement_64");
worded!(Algorithm: Md5 "md5", Sha1 "sha1", Sha256 "sha256", Sha512 "sha512");
