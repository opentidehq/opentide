//! Each function that a term calls reads the same in the canonical form.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alike::*;
#[cfg(verus_keep_ghost)]
use crate::canonical::*;
#[cfg(verus_keep_ghost)]
use crate::defaults as word;
#[cfg(verus_keep_ghost)]
use crate::form::*;
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::kept::*;
#[cfg(verus_keep_ghost)]
use crate::same::{lemma_parts, same};
use crate::words::*;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => {
        verus_proof_expr! {{ $( reveal_strlit($name); )* }}
    };
}

same! {
    /// `lower`.
    lemma_lower(r, q, j) of [lower_form(r, j)] => [lower_form(q, canonical(j))],
    when [is_call(j, "lower"@)],
    keys [],
    words [Case],
    {
        reveal(lower_form);
        let keys = seq!["case"@];
        lemma_only(j, call_keys(keys));
        letters!["args" "call" "case" "lists" "test"];
        lemma_lacks(j, call_keys(keys), "test"@);
        lemma_case(j);
    }
}
same! {
    /// `upper`.
    lemma_upper(r, q, j) of [upper_form(r, j)] => [upper_form(q, canonical(j))],
    when [is_call(j, "upper"@)],
    keys [],
    words [Case],
    {
        reveal(upper_form);
        let keys = seq!["case"@];
        lemma_only(j, call_keys(keys));
        letters!["args" "call" "case" "lists" "test"];
        lemma_lacks(j, call_keys(keys), "test"@);
        lemma_case(j);
    }
}
same! {
    /// `length`.
    lemma_length(r, q, j) of [length_form(r, j)] => [length_form(q, canonical(j))],
    when [is_call(j, "length"@)],
    keys ["unit"],
    words [TextUnit],
    {
        reveal(length_form);
        let keys = seq!["unit"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `substring`.
    lemma_substring(r, q, j) of [substring_form(r, j)] => [substring_form(q, canonical(j))],
    when [is_call(j, "substring"@)],
    keys ["unit"],
    words [TextUnit],
    {
        reveal(substring_form);
        let keys = seq!["unit"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `concat`.
    lemma_concat(r, q, j) of [concat_form(r, j)] => [concat_form(q, canonical(j))],
    when [is_call(j, "concat"@)],
    keys [],
    words [],
    {
        reveal(concat_form);
        let keys = seq!["missing"@];
        lemma_only(j, call_keys(keys));
        lemma_missing(j);
        if get(j, "missing"@) is Some {
            lemma_text_option(get(j, "missing"@)->0);
        }
    }
}
same! {
    /// `trim`.
    lemma_trim(r, q, j) of [trim_form(r, j)] => [trim_form(q, canonical(j))],
    when [is_call(j, "trim"@)],
    keys ["chars" "side"],
    words [TextSide],
    {
        reveal(trim_form);
        let keys = seq!["chars"@, "side"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `replace`.
    lemma_replace(r, q, j) of [replace_form(r, j)] => [replace_form(q, canonical(j))],
    when [is_call(j, "replace"@)],
    keys ["dialect" "first"],
    words [Case Dialect bool],
    {
        reveal(replace_form);
        let keys = seq!["dialect"@, "flags"@, "case"@, "first"@];
        lemma_only(j, call_keys(keys));
        letters!["args" "call" "case" "dialect" "first" "flags" "lists" "test"];
        lemma_lacks(j, call_keys(keys), "test"@);
        lemma_case(j);
        lemma_flags(j);
    }
}
same! {
    /// `capture`.
    lemma_capture(r, q, j) of [capture_form(r, j)] => [capture_form(q, canonical(j))],
    when [is_call(j, "capture"@)],
    keys ["all" "dialect" "group" "max" "pattern"],
    words [Case Dialect NoMatch bool],
    {
        reveal(capture_form);
        let keys = seq!["pattern"@, "dialect"@, "case"@, "flags"@, "group"@, "no_match"@, "all"@, "max"@];
        lemma_only(j, call_keys(keys));
        letters!["all" "args" "call" "case" "dialect" "flags" "group" "lists" "max" "no_match" "pattern" "test"];
        lemma_lacks(j, call_keys(keys), "test"@);
        lemma_case(j);
        lemma_flags(j);
        lemma_no_match(j);
        word::lemma_no_match();
    }
}
same! {
    /// `truncate`.
    lemma_truncate(r, q, j) of [truncate_form(r, j)] => [truncate_form(q, canonical(j))],
    when [is_call(j, "truncate"@)],
    keys ["max" "unit"],
    words [PastLength TextUnit],
    {
        reveal(truncate_form);
        let keys = seq!["max"@, "unit"@, "past"@];
        lemma_only(j, call_keys(keys));
        letters!["args" "call" "lists" "max" "node" "past" "unit"];
        lemma_lacks(j, call_keys(keys), "node"@);
        lemma_past(j);
    }
}
same! {
    /// `cast`.
    lemma_cast(r, q, j) of [cast_form(r, j)] => [cast_form(q, canonical(j))],
    when [is_call(j, "cast"@)],
    keys ["to" "unit"],
    words [Fraction Kind OnFail],
    {
        reveal(cast_form);
        let keys = seq!["to"@, "on_fail"@, "unit"@, "fraction"@];
        lemma_only(j, call_keys(keys));
        lemma_fraction(j);
        lemma_on_fail(j);
        word::lemma_fraction();
        word::lemma_on_fail();
    }
}
same! {
    /// `divide`.
    lemma_divide(r, q, j) of [divide_form(r, j)] => [divide_form(q, canonical(j))],
    when [is_call(j, "divide"@)],
    keys ["result"],
    words [Quotient],
    {
        reveal(divide_form);
        let keys = seq!["result"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `modulo`.
    lemma_modulo(r, q, j) of [modulo_form(r, j)] => [modulo_form(q, canonical(j))],
    when [is_call(j, "modulo"@)],
    keys ["result"],
    words [Whole],
    {
        reveal(modulo_form);
        let keys = seq!["result"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `log`.
    lemma_log(r, q, j) of [log_form(r, j)] => [log_form(q, canonical(j))],
    when [is_call(j, "log"@)],
    keys ["base"],
    words [],
    {
        reveal(log_form);
        let keys = seq!["base"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `round`.
    lemma_round(r, q, j) of [round_form(r, j)] => [round_form(q, canonical(j))],
    when [is_call(j, "round"@)],
    keys ["digits" "half"],
    words [Half],
    {
        reveal(round_form);
        let keys = seq!["half"@, "digits"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `coalesce`.
    lemma_coalesce(r, q, j) of [coalesce_form(r, j)] => [coalesce_form(q, canonical(j))],
    when [is_call(j, "coalesce"@)],
    keys [],
    words [bool],
    {
        reveal(coalesce_form);
        let keys = seq!["empty"@];
        lemma_only(j, call_keys(keys));
        letters!["agg" "args" "call" "empty" "lists"];
        lemma_lacks(j, call_keys(keys), "agg"@);
        lemma_empty(j);
    }
}
same! {
    /// `bin`.
    lemma_bin(r, q, j) of [bin_form(r, j)] => [bin_form(q, canonical(j))],
    when [is_call(j, "bin"@)],
    keys ["origin" "width"],
    words [],
    {
        reveal(bin_form);
        let keys = seq!["width"@, "origin"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `date_diff`.
    lemma_date_diff(r, q, j) of [date_diff_form(r, j)] => [date_diff_form(q, canonical(j))],
    when [is_call(j, "date_diff"@)],
    keys ["count" "unit" "zone"],
    words [DateCount DateUnit],
    {
        reveal(date_diff_form);
        let keys = seq!["unit"@, "count"@, "zone"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `date_part`.
    lemma_date_part(r, q, j) of [date_part_form(r, j)] => [date_part_form(q, canonical(j))],
    when [is_call(j, "date_part"@)],
    keys ["part" "zone"],
    words [DatePart],
    {
        reveal(date_part_form);
        let keys = seq!["part"@, "zone"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `format_time`.
    lemma_format_time(r, q, j) of [format_time_form(r, j)] => [format_time_form(q, canonical(j))],
    when [is_call(j, "format_time"@)],
    keys ["format" "zone"],
    words [],
    {
        reveal(format_time_form);
        let keys = seq!["format"@, "zone"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `parse_time`.
    lemma_parse_time(r, q, j) of [parse_time_form(r, j)] => [parse_time_form(q, canonical(j))],
    when [is_call(j, "parse_time"@)],
    keys ["format" "zone"],
    words [OnFail],
    {
        reveal(parse_time_form);
        let keys = seq!["format"@, "zone"@, "on_fail"@];
        lemma_only(j, call_keys(keys));
        letters!["parse_time" "cast"];
        lemma_on_fail(j);
    }
}
same! {
    /// `format_number`.
    lemma_format_number(r, q, j) of [format_number_form(r, j)] => [format_number_form(q, canonical(j))],
    when [is_call(j, "format_number"@)],
    keys ["base" "decimals" "negative" "separator" "width"],
    words [Negative],
    {
        reveal(format_number_form);
        let keys = seq!["base"@, "width"@, "decimals"@, "case"@, "separator"@, "negative"@];
        lemma_only(j, call_keys(keys));
        letters!["args" "base" "call" "case" "decimals" "lists" "negative" "separator" "test" "width"];
        lemma_lacks(j, call_keys(keys), "test"@);
        lemma_case(j);
    }
}
same! {
    /// `parse_json`.
    lemma_parse_json(r, q, j) of [parse_json_form(r, j)] => [parse_json_form(q, canonical(j))],
    when [is_call(j, "parse_json"@)],
    keys [],
    words [OnFail],
    {
        reveal(parse_json_form);
        let keys = seq!["on_fail"@];
        lemma_only(j, call_keys(keys));
        letters!["parse_json" "cast"];
        lemma_on_fail(j);
    }
}
same! {
    /// `list_map`.
    lemma_list_map(r, q, j) of [list_map_form(r, j)] => [list_map_form(q, canonical(j))],
    when [is_call(j, "list_map"@)],
    keys ["as" "do"],
    words [],
    {
        reveal(list_map_form);
        let keys = seq!["as"@, "do"@];
        lemma_only(j, call_keys(keys));
    }
}
same! {
    /// `list_filter`.
    lemma_list_filter(r, q, j) of [list_filter_form(r, j)] => [list_filter_form(q, canonical(j))],
    when [is_call(j, "list_filter"@)],
    keys ["as" "where"],
    words [],
    {
        reveal(list_filter_form);
        let keys = seq!["as"@, "where"@];
        lemma_only(j, call_keys(keys));
    }
}
verus! {

/// A character set, which is a text.
proof fn lemma_charset()
    ensures
        forall|v: Json| a_charset(v) is Some ==> #[trigger] a_charset(canonical(v)) == a_charset(v),
{
    reveal(a_charset);
}

} // verus!
same! {
    /// `url_decode`.
    lemma_url_decode(r, q, j) of [url_decode_form(r, j)] => [url_decode_form(q, canonical(j))],
    when [is_call(j, "url_decode"@)],
    keys ["charset" "plus"],
    words [OnUrlFail Plus],
    {
        reveal(url_decode_form);
        let keys = seq!["plus"@, "on_fail"@, "charset"@];
        lemma_only(j, call_keys(keys));
        letters!["url_decode" "cast"];
        lemma_on_fail(j);
        lemma_charset();
    }
}
same! {
    /// `base64_decode`.
    lemma_base64_decode(r, q, j) of [base64_decode_form(r, j)] => [base64_decode_form(q, canonical(j))],
    when [is_call(j, "base64_decode"@)],
    keys ["charset"],
    words [OnFail],
    {
        let keys = seq!["on_fail"@, "charset"@];
        lemma_only(j, call_keys(keys));
        letters!["base64_decode" "cast"];
        lemma_on_fail(j);
        lemma_charset();
    }
}
same! {
    /// `hex_decode`.
    lemma_hex_decode(r, q, j) of [hex_decode_form(r, j)] => [hex_decode_form(q, canonical(j))],
    when [is_call(j, "hex_decode"@)],
    keys ["charset"],
    words [OnFail],
    {
        reveal(hex_decode_form);
        let keys = seq!["on_fail"@, "charset"@];
        lemma_only(j, call_keys(keys));
        letters!["hex_decode" "cast"];
        lemma_on_fail(j);
        lemma_charset();
    }
}
same! {
    /// `hash`.
    lemma_hash(r, q, j) of [hash_form(r, j)] => [hash_form(q, canonical(j))],
    when [is_call(j, "hash"@)],
    keys ["algorithm"],
    words [Algorithm],
    {
        reveal(hash_form);
        let keys = seq!["algorithm"@];
        lemma_only(j, call_keys(keys));
    }
}

verus! {

/// What a term calls.
pub proof fn lemma_function(r: Readers, q: Readers, j: Json)
    requires
        is_plain(j),
        agree(r, q, below(j)),
        function_form(r, j) is Some,
    ensures
        function_form(q, canonical(j)) == function_form(r, j),
{
    reveal(function_form);
    reveal(free_1);
    reveal(free_2);
    lemma_free(j, "call"@);
    let name = get(j, "call"@)->0->Str_0;
    if name == "lower"@ {
        lemma_lower(r, q, j);
    } else if name == "upper"@ {
        lemma_upper(r, q, j);
    } else if name == "length"@ {
        lemma_length(r, q, j);
    } else if name == "substring"@ {
        lemma_substring(r, q, j);
    } else if name == "concat"@ {
        lemma_concat(r, q, j);
    } else if name == "trim"@ {
        lemma_trim(r, q, j);
    } else if name == "replace"@ {
        lemma_replace(r, q, j);
    } else if name == "capture"@ {
        lemma_capture(r, q, j);
    } else if name == "truncate"@ {
        lemma_truncate(r, q, j);
    } else if name == "cast"@ {
        lemma_cast(r, q, j);
    } else if name == "divide"@ {
        lemma_divide(r, q, j);
    } else if name == "modulo"@ {
        lemma_modulo(r, q, j);
    } else if name == "log"@ {
        lemma_log(r, q, j);
    } else if name == "round"@ {
        lemma_round(r, q, j);
    } else if name == "coalesce"@ {
        lemma_coalesce(r, q, j);
    } else if name == "bin"@ {
        lemma_bin(r, q, j);
    } else if name == "date_diff"@ {
        lemma_date_diff(r, q, j);
    } else if name == "date_part"@ {
        lemma_date_part(r, q, j);
    } else if name == "format_time"@ {
        lemma_format_time(r, q, j);
    } else if name == "parse_time"@ {
        lemma_parse_time(r, q, j);
    } else if name == "format_number"@ {
        lemma_format_number(r, q, j);
    } else if name == "parse_json"@ {
        lemma_parse_json(r, q, j);
    } else if name == "list_map"@ {
        lemma_list_map(r, q, j);
    } else if name == "list_filter"@ {
        lemma_list_filter(r, q, j);
    } else if name == "url_decode"@ {
        lemma_url_decode(r, q, j);
    } else if name == "base64_decode"@ {
        lemma_base64_decode(r, q, j);
    } else if name == "hex_decode"@ {
        lemma_hex_decode(r, q, j);
    } else if name == "hash"@ {
        lemma_hash(r, q, j);
    } else {
        lemma_only(j, call_keys(Seq::empty()));
    }
}

/// No function has a key `row`.
#[verifier::rlimit(20)]
#[verifier::spinoff_prover]
pub proof fn lemma_call_is_no_row(r: Readers, j: Json)
    requires
        function_form(r, j) is Some,
    ensures
        !has_key(j, "row"@),
{
    reveal(function_form);
    letters!["algorithm" "all" "args" "as" "at" "base" "call" "case" "chars" "charset" "count" "decimals" "dialect" "digits" "do" "empty" "first" "flags" "format" "fraction" "group" "half" "lists" "max" "missing" "negative" "no_match" "on_fail" "origin" "part" "past" "pattern" "plus" "result" "row" "separator" "side" "to" "unit" "via" "where" "width" "written" "zone"];
    let name = get(j, "call"@)->0->Str_0;
    if name == "lower"@ {
        reveal(lower_form);
        lemma_lacks(j, call_keys(seq!["case"@]), "row"@);
    } else if name == "upper"@ {
        reveal(upper_form);
        lemma_lacks(j, call_keys(seq!["case"@]), "row"@);
    } else if name == "length"@ {
        reveal(length_form);
        lemma_lacks(j, call_keys(seq!["unit"@]), "row"@);
    } else if name == "substring"@ {
        reveal(substring_form);
        lemma_lacks(j, call_keys(seq!["unit"@]), "row"@);
    } else if name == "concat"@ {
        reveal(concat_form);
        lemma_lacks(j, call_keys(seq!["missing"@]), "row"@);
    } else if name == "trim"@ {
        reveal(trim_form);
        lemma_lacks(j, call_keys(seq!["chars"@, "side"@]), "row"@);
    } else if name == "replace"@ {
        reveal(replace_form);
        lemma_lacks(j, call_keys(seq!["dialect"@, "flags"@, "case"@, "first"@]), "row"@);
    } else if name == "capture"@ {
        reveal(capture_form);
        lemma_lacks(
            j,
            call_keys(
                seq![
                    "pattern"@,
                    "dialect"@,
                    "case"@,
                    "flags"@,
                    "group"@,
                    "no_match"@,
                    "all"@,
                    "max"@,
                ],
            ),
            "row"@,
        );
    } else if name == "truncate"@ {
        reveal(truncate_form);
        lemma_lacks(j, call_keys(seq!["max"@, "unit"@, "past"@]), "row"@);
    } else if name == "cast"@ {
        reveal(cast_form);
        lemma_lacks(j, call_keys(seq!["to"@, "on_fail"@, "unit"@, "fraction"@]), "row"@);
    } else if name == "divide"@ {
        reveal(divide_form);
        lemma_lacks(j, call_keys(seq!["result"@]), "row"@);
    } else if name == "modulo"@ {
        reveal(modulo_form);
        lemma_lacks(j, call_keys(seq!["result"@]), "row"@);
    } else if name == "log"@ {
        reveal(log_form);
        lemma_lacks(j, call_keys(seq!["base"@]), "row"@);
    } else if name == "round"@ {
        reveal(round_form);
        lemma_lacks(j, call_keys(seq!["half"@, "digits"@]), "row"@);
    } else if name == "coalesce"@ {
        reveal(coalesce_form);
        lemma_lacks(j, call_keys(seq!["empty"@]), "row"@);
    } else if name == "bin"@ {
        reveal(bin_form);
        lemma_lacks(j, call_keys(seq!["width"@, "origin"@]), "row"@);
    } else if name == "date_diff"@ {
        reveal(date_diff_form);
        lemma_lacks(j, call_keys(seq!["unit"@, "count"@, "zone"@]), "row"@);
    } else if name == "date_part"@ {
        reveal(date_part_form);
        lemma_lacks(j, call_keys(seq!["part"@, "zone"@]), "row"@);
    } else if name == "format_time"@ {
        reveal(format_time_form);
        lemma_lacks(j, call_keys(seq!["format"@, "zone"@]), "row"@);
    } else if name == "parse_time"@ {
        reveal(parse_time_form);
        lemma_lacks(j, call_keys(seq!["format"@, "zone"@, "on_fail"@]), "row"@);
    } else if name == "format_number"@ {
        reveal(format_number_form);
        lemma_lacks(
            j,
            call_keys(seq!["base"@, "width"@, "decimals"@, "case"@, "separator"@, "negative"@]),
            "row"@,
        );
    } else if name == "parse_json"@ {
        reveal(parse_json_form);
        lemma_lacks(j, call_keys(seq!["on_fail"@]), "row"@);
    } else if name == "list_map"@ {
        reveal(list_map_form);
        lemma_lacks(j, call_keys(seq!["as"@, "do"@]), "row"@);
    } else if name == "list_filter"@ {
        reveal(list_filter_form);
        lemma_lacks(j, call_keys(seq!["as"@, "where"@]), "row"@);
    } else if name == "url_decode"@ {
        reveal(url_decode_form);
        lemma_lacks(j, call_keys(seq!["plus"@, "on_fail"@, "charset"@]), "row"@);
    } else if name == "base64_decode"@ {
        lemma_lacks(j, call_keys(seq!["on_fail"@, "charset"@]), "row"@);
    } else if name == "hex_decode"@ {
        reveal(hex_decode_form);
        lemma_lacks(j, call_keys(seq!["on_fail"@, "charset"@]), "row"@);
    } else if name == "hash"@ {
        reveal(hash_form);
        lemma_lacks(j, call_keys(seq!["algorithm"@]), "row"@);
    } else {
        lemma_lacks(j, call_keys(Seq::empty()), "row"@);
    }
}

} // verus!
