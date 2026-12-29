//! Where a part stands and how the query writes it (`at`, `via`, `written`) say
//! nothing of what the part is: read with them or without, it is the same.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{canonical, get};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, is_plain, only, predicate_form, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::same_module::theorem_same_part;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    lemma_read, lemma_read_plan, lemma_read_term, plainly, put_in, says, says_plan, says_term,
};

verus! {

/// Whether one value is another with where it is written, and how.
pub open spec fn dressed(j: formal::Json, of: formal::Json) -> bool {
    &&& j is Object <==> of is Object
    &&& forall|k: Seq<char>|
        k != "at"@ && k != "via"@ && k != "written"@ ==> #[trigger] get(j, k) == get(of, k)
    &&& forall|keys: Seq<Seq<char>>| #[trigger] only(j, keys) ==> only(of, keys)
}

/// Where a predicate is says nothing of what it is.
pub proof fn lemma_dressed(j: formal::Json, of: formal::Json, p: means::Predicate)
    requires
        dressed(j, of),
        says(j, p),
    ensures
        says(of, p),
{
    letters!["at" "via" "written" "all" "any" "not" "settle" "lit" "present" "empty_list" "truth" "some" "every" "as" "where"
     "test" "op" "values" "match" "case" "elements" "negated" "missing" "both_missing" "dialect" "flags" "span" "wildcards"
     "tokenizer" "part" "from" "open" "id" "reason" "example"];
    let deep = lemma_read(j, p);
    reveal(form::predicate_form);
    reveal(form::test_form);
    reveal(form::op_form);
    assert(predicate_form(readers(deep), of) == Some(p));
    reveal(says);
    reveal(form::readers);
    assert((readers(deep + 1).predicate)(of) == Some(p));
}

/// Nor does who wrote it say anything of it: a predicate read with that is read
/// without.
// Its own query: a new module of the crate (`cql::texts::java`) tips it past its limit in the shared one.
#[verifier::spinoff_prover]
pub proof fn lemma_marked(j: formal::Json, of: formal::Json, who: formal::Json, p: means::Predicate)
    requires
        put_in(of, "from"@, who, j),
        get(of, "from"@) is None,
        says(j, p),
    ensures
        says(of, p),
{
    letters!["at" "via" "written" "all" "any" "not" "settle" "lit" "present" "empty_list" "truth" "some" "every" "as" "where"
     "test" "op" "values" "match" "case" "elements" "negated" "missing" "both_missing" "dialect" "flags" "span" "wildcards"
     "tokenizer" "part" "from" "open" "id" "reason" "example"];
    let deep = lemma_read(j, p);
    reveal(form::predicate_form);
    reveal(form::test_form);
    reveal(form::op_form);
    reveal(form::only);
    assert forall|keys: Seq<Seq<char>>| #[trigger] only(j, keys) implies only(of, keys) by {}
    assert(predicate_form(readers(deep), of) == Some(p));
    reveal(says);
    reveal(form::readers);
    assert((readers(deep + 1).predicate)(of) == Some(p));
}

/// What has the shape of a term keeps it.
pub proof fn lemma_dressed_plainly(j: formal::Json, of: formal::Json)
    requires
        dressed(j, of),
    ensures
        plainly(of) ==> plainly(j),
{
    letters!["at" "via" "written" "row"];
}

/// Saying where a part is, or how it is written, dresses it.
pub proof fn lemma_dress(j: formal::Json, of: formal::Json, key: Seq<char>)
    requires
        key == "at"@ || key == "via"@ || key == "written"@,
        get(of, key) is None,
        exists|v: formal::Json| put_in(of, key, v, j),
    ensures
        dressed(j, of),
{
    letters!["at" "via" "written"];
    reveal(form::only);
}

} // verus!

/// One lemma for each form: what is read of a dressed value is read of the
/// value.
macro_rules! undressed {
    ($($lemma:ident: $form:ident [$($name:literal)*];)*) => { verus! { $(
        proof fn $lemma(r: form::Readers, j: formal::Json, of: formal::Json)
            requires
                dressed(j, of),
            ensures
                form::$form(r, j) is Some ==> form::$form(r, of) == form::$form(r, j),
        {
            letters!["at" "via" "written" $($name)*];
            reveal(form::$form);
            reveal(form::keyed_by);
            reveal(form::opaque);
        }
    )* } };
}

undressed! {
    undress_opaque: opaque ["why" "box" "args" "reads" "same_answer" "on_failure" "holds"];
    undress_source: source_form ["node" "name" "clock" "window"];
    undress_reference: reference_form ["node" "name" "columns"];
    undress_alerts: alerts_form ["node" "rule" "clock" "window"];
    undress_values: values_form ["node" "columns" "rows"];
    undress_ref: ref_form ["node" "plan"];
    undress_filter: filter_form ["node" "input" "where" "from"];
    undress_map: map_form ["node" "input" "set" "keep" "keep_like" "drop" "drop_like"];
    undress_expand: expand_form ["node" "input" "columns" "missing" "empty" "index" "maps"];
    undress_hop: hop_form ["node" "input" "time" "size" "step" "as" "origin" "partial"];
    undress_union: union_form ["node" "inputs" "tag"];
    undress_group: group_form ["node" "input" "keys" "aggs" "max_groups" "past" "on_empty" "missing_key" "list_key"];
    undress_window: window_form ["node" "input" "partition" "order" "frame" "aggs" "reset" "missing_key" "list_key"];
    undress_session: session_form ["node" "input" "partition" "order" "time" "as" "first" "starts" "ends" "max_gap" "max_span" "max_rows" "edge" "missing_key" "list_key"];
    undress_scan: scan_form ["node" "input" "partition" "order" "state" "steps" "emit" "missing_key" "list_key"];
    undress_fill: fill_form ["node" "input" "keys" "axis" "from" "to" "step" "set" "on_empty"];
    undress_keep: keep_form ["node" "input" "n" "order" "per" "ties" "past" "missing_key" "list_key"];
    undress_join: join_form ["node" "kind" "left" "right" "on" "where" "names" "clash" "missing_key" "list_key"];
    undress_sequence: sequence_form ["node" "steps" "order" "ties" "within" "pick" "in_order" "reuse" "edge" "until" "settled" "missing_key" "list_key"];
    undress_path: path_form ["node" "link" "from" "to" "min" "max" "as" "time" "start" "end"];
    undress_apply: apply_form ["node" "input" "params" "plan" "kind" "max" "past"];
    undress_box: box_form ["node" "box" "args" "why" "reads" "same_answer" "on_failure" "holds" "inputs" "rows" "sets"];
    undress_write: write_form ["node" "input" "target"];
    undress_lower: lower_form ["case"];
    undress_upper: upper_form ["case"];
    undress_length: length_form ["unit"];
    undress_substring: substring_form ["unit"];
    undress_concat: concat_form ["missing" "spread"];
    undress_trim: trim_form ["chars" "side"];
    undress_replace: replace_form ["dialect" "flags" "case" "first"];
    undress_capture: capture_form ["pattern" "dialect" "case" "flags" "group" "no_match" "all" "max"];
    undress_truncate: truncate_form ["max" "unit" "past"];
    undress_cast: cast_form ["to" "on_fail" "unit" "fraction"];
    undress_divide: divide_form ["result"];
    undress_modulo: modulo_form ["result"];
    undress_log: log_form ["base"];
    undress_round: round_form ["half" "digits"];
    undress_coalesce: coalesce_form ["empty"];
    undress_bin: bin_form ["width" "origin"];
    undress_date_diff: date_diff_form ["unit" "count" "zone" "UTC"];
    undress_date_part: date_part_form ["part" "zone" "UTC"];
    undress_format_time: format_time_form ["format" "zone" "UTC"];
    undress_parse_time: parse_time_form ["format" "zone" "on_fail" "UTC"];
    undress_format_number: format_number_form ["base" "width" "decimals" "case" "separator" "negative" "lower" "upper"];
    undress_parse_json: parse_json_form ["on_fail"];
    undress_list_map: list_map_form ["as" "do"];
    undress_list_filter: list_filter_form ["as" "where"];
    undress_url_decode: url_decode_form ["plus" "on_fail" "charset"];
    undress_base64_decode: base64_decode_form ["on_fail" "charset"];
    undress_hex_decode: hex_decode_form ["on_fail" "charset"];
    undress_hash: hash_form ["algorithm"];
}

verus! {

/// The options of a function.
proof fn undress_function(r: form::Readers, j: formal::Json, of: formal::Json)
    requires
        dressed(j, of),
    ensures
        form::function_form(r, j) is Some ==> form::function_form(r, of) == form::function_form(
            r,
            j,
        ),
{
    letters!["at" "via" "written" "call"];
    reveal(form::function_form);
    undress_lower(r, j, of);
    undress_upper(r, j, of);
    undress_length(r, j, of);
    undress_substring(r, j, of);
    undress_concat(r, j, of);
    undress_trim(r, j, of);
    undress_replace(r, j, of);
    undress_capture(r, j, of);
    undress_truncate(r, j, of);
    undress_cast(r, j, of);
    undress_divide(r, j, of);
    undress_modulo(r, j, of);
    undress_log(r, j, of);
    undress_round(r, j, of);
    undress_coalesce(r, j, of);
    undress_bin(r, j, of);
    undress_date_diff(r, j, of);
    undress_date_part(r, j, of);
    undress_format_time(r, j, of);
    undress_parse_time(r, j, of);
    undress_format_number(r, j, of);
    undress_parse_json(r, j, of);
    undress_list_map(r, j, of);
    undress_list_filter(r, j, of);
    undress_url_decode(r, j, of);
    undress_base64_decode(r, j, of);
    undress_hex_decode(r, j, of);
    undress_hash(r, j, of);
}

/// Any node of a plan.
proof fn undress_plan(r: form::Readers, j: formal::Json, of: formal::Json)
    requires
        dressed(j, of),
        form::plan_form(r, j) is Some,
    ensures
        form::plan_form(r, of) == form::plan_form(r, j),
{
    letters!["at" "via" "written" "node"];
    reveal(form::plan_form);
    undress_source(r, j, of);
    undress_reference(r, j, of);
    undress_alerts(r, j, of);
    undress_values(r, j, of);
    undress_ref(r, j, of);
    undress_filter(r, j, of);
    undress_map(r, j, of);
    undress_expand(r, j, of);
    undress_hop(r, j, of);
    undress_union(r, j, of);
    undress_group(r, j, of);
    undress_window(r, j, of);
    undress_session(r, j, of);
    undress_scan(r, j, of);
    undress_fill(r, j, of);
    undress_keep(r, j, of);
    undress_join(r, j, of);
    undress_sequence(r, j, of);
    undress_path(r, j, of);
    undress_apply(r, j, of);
    undress_box(r, j, of);
    undress_write(r, j, of);
}

/// The value of a constant.
proof fn undress_constant(j: formal::Json, of: formal::Json)
    requires
        dressed(j, of),
    ensures
        form::constant(of) == form::constant(j),
{
    letters!["at" "via" "written" "const" "type"];
    reveal(form::constant);
}

/// Any term.
proof fn undress_term(r: form::Readers, j: formal::Json, of: formal::Json)
    requires
        dressed(j, of),
        form::term_form(r, j) is Some,
    ensures
        form::term_form(r, of) == form::term_form(r, j),
{
    letters!["at" "via" "written" "field" "of" "const" "type" "from" "call" "args" "lists" "choose" "else" "bool" "scalar" "column" "params" "run" "param" "element" "row" "box" "open" "id" "reason" "example" "values"];
    undress_function(r, j, of);
    undress_opaque(r, j, of);
    undress_constant(j, of);
    reveal(form::term_form);
    assert(get(j, "field"@) == get(of, "field"@));
    assert(get(j, "of"@) == get(of, "of"@));
    assert(get(j, "const"@) == get(of, "const"@));
    assert(get(j, "type"@) == get(of, "type"@));
    assert(get(j, "from"@) == get(of, "from"@));
    assert(get(j, "call"@) == get(of, "call"@));
    assert(get(j, "args"@) == get(of, "args"@));
    assert(get(j, "lists"@) == get(of, "lists"@));
    assert(get(j, "choose"@) == get(of, "choose"@));
    assert(get(j, "else"@) == get(of, "else"@));
    assert(get(j, "bool"@) == get(of, "bool"@));
    assert(get(j, "scalar"@) == get(of, "scalar"@));
    assert(get(j, "column"@) == get(of, "column"@));
    assert(get(j, "params"@) == get(of, "params"@));
    assert(get(j, "run"@) == get(of, "run"@));
    assert(get(j, "param"@) == get(of, "param"@));
    assert(get(j, "element"@) == get(of, "element"@));
    assert(get(j, "row"@) == get(of, "row"@));
    assert(get(j, "box"@) == get(of, "box"@));
    assert(get(j, "open"@) == get(of, "open"@));
    assert(get(j, "id"@) == get(of, "id"@));
    assert(get(j, "reason"@) == get(of, "reason"@));
    assert(get(j, "example"@) == get(of, "example"@));
    assert(get(j, "values"@) == get(of, "values"@));
}

} // verus!

verus! {

/// Where a term is says nothing of what it is.
pub proof fn lemma_dressed_term(j: formal::Json, of: formal::Json, x: means::Term)
    requires
        dressed(j, of),
        says_term(j, x),
    ensures
        says_term(of, x),
{
    let deep = lemma_read_term(j, x);
    undress_term(readers(deep), j, of);
    reveal(says_term);
    reveal(form::readers);
    assert((readers(deep + 1).term)(of) == Some(x));
}

/// Where a plan is says nothing of what it is.
pub proof fn lemma_dressed_plan(j: formal::Json, of: formal::Json, p: means::Plan)
    requires
        dressed(j, of),
        says_plan(j, p),
    ensures
        says_plan(of, p),
{
    let deep = lemma_read_plan(j, p);
    undress_plan(readers(deep), j, of);
    reveal(says_plan);
    reveal(form::readers);
    assert((readers(deep + 1).plan)(of) == Some(p));
}

} // verus!

verus! {

/// Two values with one canonical form are one predicate: they differ in what says
/// nothing of a module (`at`, `via`, `written`, `reason`) and in defaults alone.
pub proof fn lemma_one_form(
    a: formal::Json,
    b: formal::Json,
    p: means::Predicate,
    q: means::Predicate,
)
    requires
        canonical(a) == canonical(b),
        is_plain(a),
        is_plain(b),
        says(a, p),
        says(b, q),
    ensures
        p == q,
{
    reveal(says);
    let n = choose|deep: nat| (#[trigger] readers(deep).predicate)(a) == Some(p);
    let m = choose|deep: nat| (#[trigger] readers(deep).predicate)(b) == Some(q);
    theorem_same_part(a, n);
    theorem_same_part(b, m);
}

/// The same of two plans.
pub proof fn lemma_one_form_plan(a: formal::Json, b: formal::Json, p: means::Plan, q: means::Plan)
    requires
        canonical(a) == canonical(b),
        is_plain(a),
        is_plain(b),
        says_plan(a, p),
        says_plan(b, q),
    ensures
        p == q,
{
    reveal(says_plan);
    let n = choose|deep: nat| (#[trigger] readers(deep).plan)(a) == Some(p);
    let m = choose|deep: nat| (#[trigger] readers(deep).plan)(b) == Some(q);
    theorem_same_part(a, n);
    theorem_same_part(b, m);
}

} // verus!
