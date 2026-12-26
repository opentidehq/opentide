//! The commands that take field lists and options: `table`, `fields`,
//! `rename`, `dedup`, `sort`, `head`, `tail`, `rex`, `fillnull`, `mvexpand`
//! and `makemv`. A list is entries separated by spaces or commas; Splunk
//! reads a comma as a separator, so it takes a doubled or trailing one.

use super::expr;
use super::search;
use super::stats::{
    at_bare_boolean, at_call, at_field, at_option, at_quoted_name, at_stage_end, command_option,
    kw, list_commas, name_leaf, option_name, option_value,
};
use super::{at_name, at_word, leaf};
use crate::syntax::SyntaxKind as K;
use opentide_parse::Parser;
use rowan::{TextRange, TextSize};

/// Whether `word` names a command of this module.
pub(super) fn is_table_command(word: &str) -> bool {
    matches!(
        word,
        "table"
            | "fields"
            | "rename"
            | "dedup"
            | "sort"
            | "head"
            | "tail"
            | "rex"
            | "fillnull"
            | "mvexpand"
            | "makemv"
    )
}

/// Reads the command at the current token.
pub(super) fn command(p: &mut Parser<'_>, name: &str) {
    let (node, keyword) = match name {
        "table" => (K::TABLE_COMMAND, K::TABLE_KW),
        "fields" => (K::FIELDS_COMMAND, K::FIELDS_KW),
        "rename" => (K::RENAME_COMMAND, K::RENAME_KW),
        "dedup" => (K::DEDUP_COMMAND, K::DEDUP_KW),
        "sort" => (K::SORT_COMMAND, K::SORT_KW),
        "head" => (K::HEAD_COMMAND, K::HEAD_KW),
        "tail" => (K::TAIL_COMMAND, K::TAIL_KW),
        "rex" => (K::REX_COMMAND, K::REX_KW),
        "fillnull" => (K::FILLNULL_COMMAND, K::FILLNULL_KW),
        "mvexpand" => (K::MVEXPAND_COMMAND, K::MVEXPAND_KW),
        _ => (K::MAKEMV_COMMAND, K::MAKEMV_KW),
    };
    let m = p.start();
    p.bump_as(keyword.raw());
    match node {
        K::TABLE_COMMAND => {
            if !field_list(p) {
                p.error("expected a field");
            }
        }
        K::FIELDS_COMMAND => {
            if p.current() == K::MINUS.raw() || p.current() == K::PLUS.raw() {
                p.bump();
            }
            field_list(p);
        }
        K::RENAME_COMMAND => rename(p),
        K::DEDUP_COMMAND => dedup(p),
        K::SORT_COMMAND => sort(p),
        K::HEAD_COMMAND => head(p),
        K::TAIL_COMMAND => {
            if at_word(p, "limit") && at_option(p) {
                command_option(p);
            } else {
                number(p);
            }
        }
        K::REX_COMMAND => rex(p),
        K::FILLNULL_COMMAND => fillnull(p),
        K::MVEXPAND_COMMAND => mvexpand(p),
        _ => makemv(p),
    }
    m.complete(p, node.raw());
}

fn number(p: &mut Parser<'_>) {
    if p.current() == K::NUMBER_TOKEN.raw() {
        leaf(p, K::NUMBER, K::NUMBER_TOKEN);
    }
}

/// A name, wildcard, quoted name or macro, as a node. `false` when the
/// current token is none.
fn field_name(p: &mut Parser<'_>) -> bool {
    let kind = p.current();
    if at_field(p) {
        name_leaf(p);
    } else if kind == K::GLOB_TOKEN.raw() {
        leaf(p, K::GLOB, K::GLOB_TOKEN);
    } else if kind == K::STRING_TOKEN.raw() {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else if kind == K::MACRO_TOKEN.raw() {
        search::macro_call(p);
    } else {
        return false;
    }
    true
}

/// `a, b*, "c"`: one or more fields, with any number of commas before,
/// between and after them, as Splunk takes them (#5084).
fn field_list(p: &mut Parser<'_>) -> bool {
    let mut any = false;
    loop {
        list_commas(p, any);
        if at_stage_end(p) || !field_name(p) {
            break;
        }
        any = true;
    }
    any
}

/// `head [n | expression] options`, with the options also before: `head null=t (count > 5)`.
/// Another name with a `=` is a comparison: `head user="root"`.
// unproved(pending #5186)
fn head(p: &mut Parser<'_>) {
    let mut until = false;
    loop {
        list_commas(p, false);
        if at_option(p) && ["limit", "null", "keeplast"].iter().any(|o| at_word(p, o)) {
            head_option(p);
        } else if until || at_stage_end(p) {
            break;
        } else {
            until = true;
            // A number is the count but where it starts the condition: `head 1. > 0`.
            let point = p.nth(1) == K::DOT.raw() && p.touches(0);
            if p.current() == K::NUMBER_TOKEN.raw() && p.nth(1) != K::GT.raw() && !point {
                number(p);
            } else if expr::expression(p).is_none() {
                break;
            }
        }
    }
}

/// An option of `head`. Its value is one word: in `null=t (x > 5)` the parenthesis is the condition.
fn head_option(p: &mut Parser<'_>) {
    let m = p.start();
    option_name(p);
    p.bump();
    if super::stats::at_name(p) {
        name_leaf(p);
    } else if !option_value(p) {
        p.error("missing the value of the option");
    }
    m.complete(p, K::COMMAND_OPTION.raw());
}

/// `rename a as b, DNS.* as *`.
fn rename(p: &mut Parser<'_>) {
    let mut any = false;
    loop {
        list_commas(p, any);
        if at_stage_end(p) {
            break;
        }
        let item = p.start();
        let kind = p.current();
        let quoted_end = p.current_range().map(TextRange::end);
        if p.current() == K::PREFIX_FIELD.raw() {
            name_leaf(p);
        } else if at_bare_boolean(p) {
            p.err_and_bump("expected `(` after the name");
        } else if at_call(p) {
            expr::name_or_call(p);
        } else if kind == K::MACRO_TOKEN.raw() || !field_name(p) {
            if kind != K::MACRO_TOKEN.raw() {
                item.abandon(p);
                break;
            }
            // A macro stands for a field in a list, not in a rename.
            item.abandon(p);
            break;
        }
        if kind == K::STRING_TOKEN.raw() {
            glued_rest(p, quoted_end);
        }
        p.eat(K::COMMA.raw());
        if kw(p, "as") {
            p.bump_as(K::AS_KW.raw());
            let kind = p.current();
            let quoted_end = p.current_range().map(TextRange::end);
            if !field_name(p) || p.current() == K::MACRO_TOKEN.raw() {
                p.error("expected a new name after `as`");
            } else if kind == K::STRING_TOKEN.raw() {
                glued_rest(p, quoted_end);
            }
        } else {
            p.error("expected `as`");
        }
        item.complete(p, K::RENAME_ITEM.raw());
        any = true;
    }
    if !any {
        p.error("expected a field to rename");
    }
}

/// The rest of a quoted name that runs on with no space, as Splunk reads one
/// word: `"Processes".*` is the wildcard `Processes.*` (ESCU's searches write
/// it through `drop_dm_object_name("Processes")`, which renames
/// `$object$.* AS *`). `quoted_end` is where the quoted part ended.
fn glued_rest(p: &mut Parser<'_>, quoted_end: Option<TextSize>) {
    let glued = quoted_end.is_some_and(|end| p.current_range().is_some_and(|r| r.start() == end));
    if !glued {
        return;
    }
    if p.current() == K::GLOB_TOKEN.raw() {
        leaf(p, K::GLOB, K::GLOB_TOKEN);
    } else if super::stats::at_name(p) && !kw(p, "as") {
        name_leaf(p);
    }
}

const DEDUP_OPTIONS: [(&str, K); 3] = [
    ("keepevents", K::KEEPEVENTS_KW),
    ("keepempty", K::KEEPEMPTY_KW),
    ("consecutive", K::CONSECUTIVE_KW),
];

/// `keepevents`, `keepempty` and `consecutive` are keywords of `dedup`.
/// In another case than lower, the word is the option only with its `=`.
fn at_dedup_option(p: &Parser<'_>) -> bool {
    DEDUP_OPTIONS
        .iter()
        .any(|(n, _)| at_name(p, n) || (at_word(p, n) && at_option(p)))
}

fn dedup_option(p: &mut Parser<'_>) {
    let m = p.start();
    let keyword = DEDUP_OPTIONS
        .iter()
        .find(|(n, _)| at_word(p, n))
        .map_or(K::KEEPEVENTS_KW, |(_, k)| *k);
    p.bump_as(keyword.raw());
    if p.eat(K::EQ.raw()) {
        // A boolean, which Splunk also takes as `1`, `0` and in quotes. Which name is one is the
        // analysis's business.
        if p.current() == K::IDENT.raw() {
            expr::name_or_call(p);
        } else if p.current() == K::NUMBER_TOKEN.raw() {
            leaf(p, K::NUMBER, K::NUMBER_TOKEN);
        } else if at_quoted_name(p) {
            leaf(p, K::STR, K::STRING_TOKEN);
        } else {
            p.error("expected a value");
        }
    } else {
        p.error("expected `=`");
    }
    m.complete(p, K::DEDUP_OPTION.raw());
}

/// `dedup [n] options fields options [sortby keys]`.
fn dedup(p: &mut Parser<'_>) {
    number(p);
    while at_dedup_option(p) {
        dedup_option(p);
    }
    let mut any = false;
    loop {
        list_commas(p, any);
        if at_stage_end(p) || at_word(p, "sortby") || at_dedup_option(p) || !field_name(p) {
            break;
        }
        any = true;
    }
    if !any {
        p.error("expected a field");
    }
    while at_dedup_option(p) {
        dedup_option(p);
    }
    if at_word(p, "sortby") {
        p.bump_as(K::SORTBY_KW.raw());
        let mut keys = false;
        loop {
            list_commas(p, keys);
            if keys && at_dedup_option(p) {
                dedup_option(p);
                continue;
            }
            if !sort_item(p) {
                break;
            }
            keys = true;
        }
        if !keys {
            p.error("expected a sort key");
        }
    }
}

/// `+x`, `-x`, `x`, `"x y"`, `num(x)`; a sign wants its key.
fn sort_item(p: &mut Parser<'_>) -> bool {
    let m = p.start();
    let signed = p.current() == K::PLUS.raw() || p.current() == K::MINUS.raw();
    if signed {
        p.bump();
    }
    if at_bare_boolean(p) {
        p.err_and_bump("expected `(` after the name");
    } else if at_call(p) {
        expr::name_or_call(p);
    } else if at_field(p) {
        name_leaf(p);
    } else if at_quoted_name(p) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else if signed {
        p.error("expected a field after the sign");
    } else {
        m.abandon(p);
        return false;
    }
    m.complete(p, K::SORT_ITEM.raw());
    true
}

/// `sort [n] options keys options [desc]`: the options come before or after
/// the keys, not among them.
fn sort(p: &mut Parser<'_>) {
    number(p);
    while at_option(p) {
        command_option(p);
    }
    let mut keys = 0;
    loop {
        list_commas(p, keys > 0);
        if at_stage_end(p)
            || at_option(p)
            // After a key, `desc` and `d` are the order, not more keys.
            || (keys > 0 && (kw(p, "desc") || kw(p, "d")))
            || !sort_item(p)
        {
            break;
        }
        keys += 1;
    }
    if keys == 0 {
        p.error("expected a sort key");
    }
    while at_option(p) {
        command_option(p);
    }
    if kw(p, "desc") {
        p.bump_as(K::DESC_KW.raw());
    } else if kw(p, "d") {
        p.bump_as(K::D_KW.raw());
    }
}

/// `rex [options] "pattern" [options]`.
fn rex(p: &mut Parser<'_>) {
    let mut pattern = false;
    loop {
        // Options may be comma-separated before the pattern, not after it.
        if !pattern && p.eat(K::COMMA.raw()) {
            continue;
        }
        if at_option(p) && at_word(p, "field") {
            // `field=` names a field: a name or a quoted name.
            let m = p.start();
            name_leaf(p);
            p.bump();
            if super::stats::at_name(p) {
                name_leaf(p);
            } else if p.current() == K::STRING_TOKEN.raw() {
                leaf(p, K::STR, K::STRING_TOKEN);
            } else {
                p.error("expected a field name");
            }
            m.complete(p, K::COMMAND_OPTION.raw());
        } else if at_option(p) && (pattern || rex_option(p)) {
            command_option(p);
        } else if at_option(p) {
            // `rex user="(?<name>.*)"`: Splunk reads the whole word as the pattern.
            command_option(p);
            pattern = true;
        } else if !pattern && p.current() == K::STRING_TOKEN.raw() {
            leaf(p, K::STR, K::STRING_TOKEN);
            pattern = true;
        } else {
            break;
        }
    }
    if !pattern {
        p.error("expected a regular expression");
    }
}

/// Whether an option of `rex` starts here.
fn rex_option(p: &Parser<'_>) -> bool {
    ["mode", "max_match", "offset_field"]
        .into_iter()
        .any(|name| at_word(p, name))
}

/// `fillnull [value=x] [fields]`: everything optional.
fn fillnull(p: &mut Parser<'_>) {
    loop {
        if at_option(p) {
            command_option(p);
        } else if p.eat(K::COMMA.raw()) {
        } else if at_stage_end(p) || !field_name(p) {
            break;
        }
    }
}

/// The one field of `mvexpand`, in quotes or not.
fn expanded_field(p: &mut Parser<'_>) {
    if at_field(p) {
        name_leaf(p);
    } else if p.current() == K::STRING_TOKEN.raw() {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        p.error("expected a field");
    }
}

/// `mvexpand [options] field [options]`, `mvexpand(field)`.
fn mvexpand(p: &mut Parser<'_>) {
    while at_option(p) {
        command_option(p);
    }
    if p.current() == K::L_PAREN.raw() {
        p.bump();
        expanded_field(p);
        if !p.eat(K::R_PAREN.raw()) {
            p.error("missing `)`");
        }
    } else {
        list_commas(p, false);
        expanded_field(p);
        list_commas(p, false);
    }
    while at_option(p) {
        command_option(p);
    }
}

/// `makemv [delim="x"] [options] field`; `delim` is a keyword.
fn makemv(p: &mut Parser<'_>) {
    makemv_options(p);
    list_commas(p, false);
    if at_field(p) {
        name_leaf(p);
    } else if at_quoted_name(p) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        p.error("expected a field");
    }
    list_commas(p, false);
    makemv_options(p);
}

/// The options of `makemv`, which stand before its field or after it.
fn makemv_options(p: &mut Parser<'_>) {
    loop {
        if at_name(p, "delim") || (at_word(p, "delim") && at_option(p)) {
            p.bump_as(K::DELIM_KW.raw());
            if p.eat(K::EQ.raw()) {
                if p.current() == K::STRING_TOKEN.raw() {
                    leaf(p, K::STR, K::STRING_TOKEN);
                } else {
                    p.error("expected a string");
                }
            } else {
                p.error("expected `=`");
            }
        } else if at_option(p) {
            command_option(p);
        } else {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::render;

    #[test]
    fn field_lists_take_commas_anywhere() {
        assert!(render("| table a, , b*, \"c\" `m`,").ends_with("--\n"));
        assert!(render("| table").contains("expected a field"));
        assert!(render("| fields - a, b").ends_with("--\n"));
        assert!(render("| fields").ends_with("--\n"));
    }

    /// Splunk 10.6.1 runs each of these (#5084).
    #[test]
    fn quoted_names_and_extra_commas() {
        for valid in [
            r#"| sort "Display Name""#,
            r#"| sort 0 - "Display Name", +b"#,
            r#"| sort -"Display Name" desc"#,
            "| sort a,",
            "| sort ,a,,b",
            "| dedup a, b,",
            "| dedup ,a sortby -b,,c,",
            "| table ,a",
            "| fields - ,a",
            "| rename ,a as b",
            "| mvexpand a,",
            r#"| makemv delim="," "Display Name""#,
            "| makemv a,",
            "| head 10,",
            "| spath a,",
            "| stats count by ,a",
            r#"| join "Display Name", b [ search c ]"#,
            r#"| regex "Display Name"="x""#,
            r#"| regex "Display Name"!="x""#,
            r#"| fieldformat "Display Name"="x""#,
        ] {
            let out = render(valid);
            assert!(out.ends_with("--\n"), "{valid}: {out}");
        }
        // Splunk runs these too, as something else than they say.
        for refused in [
            "| sort 'b c'",
            "| join 'b c' [ search c ]",
            "| stats count by a*",
            "| eval ,a=1",
            "| eval a=1,,b=2",
            "| table ,",
            "| sort ,",
        ] {
            let out = render(refused);
            assert!(!out.ends_with("--\n"), "{refused}: {out}");
        }
    }

    #[test]
    fn rename_dedup_sort_and_the_small_ones() {
        assert!(render("| rename a as b, DNS.* as *").ends_with("--\n"));
        assert!(render("| rename a").contains("expected `as`"));
        // A quoted name with the rest of the word glued to it, as ESCU's
        // `drop_dm_object_name("Processes")` expands: one name to Splunk.
        for glued in [
            r#"| rename "Processes".* AS *"#,
            r#"| rename "Web".* as *, a.* as "b".*"#,
        ] {
            let out = render(glued);
            assert!(out.ends_with("--\n"), "{glued}: {out}");
        }
        // A name glued on is the rest of the word too; `as` is still the keyword.
        assert!(render(r#"| rename "a"b as c"#).ends_with("--\n"));
        assert!(render(r#"| rename "a"as c"#).ends_with("--\n"));
        // With a space it is two names, the second without its `as`.
        assert!(render(r#"| rename "Processes" .* AS *"#).contains("expected `as`"));
        assert!(render("| dedup 2 keepempty=true a b sortby -c").ends_with("--\n"));
        // An option's value is a name, a number or a text: which is a boolean, the analysis says.
        assert!(render("| dedup keepevents=x a").ends_with("--\n"));
        assert!(render("| dedup keepevents=1 a sortby b, keepempty=\"t\" c").ends_with("--\n"));
        assert!(render("| dedup keepevents=a-b a").contains("expected a value"));
        assert!(render("| sort 0 -a, +b num(c) desc").ends_with("--\n"));
        assert!(render("| sort limit=0 a d").ends_with("--\n"));
        assert!(render("| head 5 keeplast=t").ends_with("--\n"));
        assert!(render("| rex field=_raw max_match=0 \"(?<x>.)\"").ends_with("--\n"));
        assert!(render("| rex field=_raw").contains("expected a regular expression"));
        assert!(render("| fillnull value=0 a b").ends_with("--\n"));
        assert!(render("| mvexpand(x)").ends_with("--\n"));
        assert!(render("| mvexpand \"t{}\" limit=2").ends_with("--\n"));
        assert!(render("| makemv delim=\",\" x").ends_with("--\n"));
    }
}
