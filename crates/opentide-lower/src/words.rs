//! The text of each word a module's options take. The words themselves are the
//! formal definition's types, so an option a module does not have cannot be
//! written.
//!
//! What is proved: the definition reads what a word is written as as that word
//! (`Reads`, in [`crate::made`]).

pub use opentide_semantics::truth::Truth;
pub use opentide_semantics::words::{
    As, BoxRows, Case, Clash, Clock, DatePart, Depends, Dialect, Dir, DropKeep, Edge, Edges,
    Elements, Fraction, Half, JoinKind, KeepTies, Kind, ListKey, Maps, Method, MissingKey, OfOne,
    OnEmpty, OnFailure, Over, PastApply, PastCap, PastGroups, PastKeep, PickKind, Place, Quantor,
    Repeats, Span, StepTies, TextUnit, TriggerOp, Unit, Wildcards, WordPart,
};

#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use vstd::prelude::*;

use crate::form::{Json, Value, boolean, int, text};
#[cfg(verus_keep_ghost)]
use crate::made::Reads;

macro_rules! words {
    ($($of:ident: $($word:ident $text:literal),+;)+) => {
        $(#[verus_verify]
        impl Value for $of {
            verus! {
            open spec fn formal(self) -> formal::Json {
                formal::Json::Str(match self { $($of::$word => $text@),+ })
            }
            }
            #[verus_spec]
            fn json(self) -> Json {
                match self { $($of::$word => text($text)),+ }
            }
        }
        verus! {
        #[cfg(verus_keep_ghost)]
        impl Reads for $of {
            proof fn lemma_reads(self) {
                $(reveal_strlit($text);)+
                lemma_word(self, self.formal());
            }
        }
        })+

        #[cfg(test)]
        mod tests {
            use super::*;
            use opentide_mir::Worded;

            /// Every word is read back as itself by the reader of a module.
            #[test]
            fn every_word_reads_back() {
                $($(
                    let read = <$of as Worded>::read(&$of::$word.json());
                    assert!(matches!(read, Some($of::$word)), "{}", $text);
                )+)+
            }
        }
    };
}

words! {
    As: Number "number", Str "string", Bool "bool", Time "time", Ip "ip", Auto "auto";
    BoxRows: Each "each", Some "some", Any "any";
    Case: Exact "exact", Ascii "ascii", Simple "simple", Full "full";
    Clash: Left "left", Right "right";
    Clock: Time "time", Arrived "arrived";
    DatePart: Year "year", Month "month", Day "day", Hour "hour", Minute "minute", Second "second", Weekday "weekday", Yearday "yearday";
    Depends: Args "args", Group "group", Table "table", Outside "outside";
    Dialect: Re2 "re2", Pcre "pcre", Java "java", Lucene "lucene", Rust "rust", Oniguruma "oniguruma";
    Dir: Asc "asc", Desc "desc";
    DropKeep: Drop "drop", Keep "keep";
    Edge: Stays "stays", Splits "splits";
    Edges: Closed "[]", RightOpen "[)", LeftOpen "(]", Open "()";
    Elements: Any "any", All "all", Single "single", Whole "whole";
    Fraction: Cut "cut", Floor "floor", Round "round", Missing "missing";
    Half: Away "away", Even "even", Up "up";
    JoinKind: Inner "inner", Left "left", Right "right", Full "full", Semi "semi", Anti "anti";
    KeepTies: Pick "pick", All "all";
    Kind: Bool "bool", Int "int", Real "real", Str "string", Time "time", Duration "duration", Ip "ip", List "list", Map "map";
    ListKey: Whole "whole", Missing "missing", Each "each", Every "every";
    Maps: One "one", Entries "entries";
    Method: Nearest "nearest", Linear "linear";
    MissingKey: Same "same", Drop "drop", Alone "alone";
    OnEmpty: Row "row", None "none";
    OnFailure: Missing "missing", Drop "drop", Fail "fail";
    Over: Sample "sample", Population "population";
    PastApply: Cut "cut", Fail "fail";
    PastCap: Drop "drop", Rest "rest", All "all", Fold "fold";
    PastGroups: Whole "whole", Partial "partial";
    PastKeep: Cut "cut", Fail "fail", Off "off";
    PickKind: Every "every", One "one", Pending "pending";
    Place: First "first", Last "last";
    Quantor: Any "any", All "all";
    Repeats: Always "always", Run "run", Never "never";
    Span: Whole "whole", Part "part";
    StepTies: Apart "apart", Together "together", Pick "pick";
    TextUnit: Byte "byte", Utf16 "utf16", Char "char";
    TriggerOp: Gt "gt", Ge "ge", Lt "lt", Le "le", Eq "eq", Ne "ne";
    Unit: Run "run", Row "row", Event "event", Group "group";
    Wildcards: StarMark "*?", Star "*", Sql "%_";
    WordPart: Whole "whole", Prefix "prefix", Suffix "suffix", Phrase "phrase", AllWords "all_words";
}

#[verus_verify]
impl Value for Truth {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    match self {
        Self::True => formal::Json::Bool(true),
        Self::False => formal::Json::Bool(false),
        Self::Unknown => formal::Json::Str("unknown"@),
    }
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        match self {
            Self::True => boolean(true),
            Self::False => boolean(false),
            Self::Unknown => text("unknown"),
        }
    }
}

verus! {

#[cfg(verus_keep_ghost)]
impl Reads for Truth {
    proof fn lemma_reads(self) {
        lemma_word(self, self.formal());
    }
}

} // verus!
#[verus_verify]
impl Value for OfOne {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    match self {
        Self::Missing => formal::Json::Str("missing"@),
        Self::Zero => formal::Json::Int(0),
    }
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        match self {
            Self::Missing => text("missing"),
            Self::Zero => int(0),
        }
    }
}

verus! {

#[cfg(verus_keep_ghost)]
impl Reads for OfOne {
    proof fn lemma_reads(self) {
        reveal_strlit("missing");
        lemma_word(self, self.formal());
    }
}

} // verus!
