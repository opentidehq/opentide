//! The terms of `search`: tests of fields, words of the event, subsearches.

use super::Lowering;
use super::compared::{Value, any_case, equal, glob, loose_backslash, signed, value};
use super::cuts;
use super::expression::{is, macro_box};
#[cfg(verus_keep_ghost)]
use super::meaning::{On, terms};
use super::plain::{Among, Asked, Asks, At, Compare, Directive, Given, Pipeline, Search, When};
use super::read::quoted;
use super::stages::MOST_OF_A_SUBSEARCH;
use super::table::{Kind, Table, own, whole};
#[cfg(verus_keep_ghost)]
use super::times::{
    asked_time, asked_word, is_start, is_text, lemma_asked_word, lemma_dressed_worth,
};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, From as Who, Keys, Limit, Op, Order, Predicate, Reach,
    Term, Why,
};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{As, Case, Depends, OnEmpty, OnFailure, Repeats, Truth, Wildcards, WordPart};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

/// The minor breakers of `segmenters.conf`. Every other character is a major one, but for those
/// of [`in_word`]: `[ ] < > ( ) { } | ! ; , ' " * & ? +`, white space, control characters and
/// all beyond ASCII (measured).
const MINOR: &str = r"/:=@.$#%\_-";

/// Whether a character is no breaker.
// unproved(pending #5244)
fn in_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || "^`~".contains(c)
}

/// Whether a text has a major breaker, so that no term of an event has it. A `*` is a wildcard.
// unproved(pending #5244)
fn is_cut(of: &str) -> bool {
    let coded = |(at, _)| {
        let rest = of.get(at..).unwrap_or_default().to_ascii_lowercase();
        CODES.iter().any(|code| rest.starts_with(code))
    };
    of.contains("--")
        || of.contains(|c| !(in_word(c) || MINOR.contains(c) || c == '*'))
        || of.match_indices('%').any(coded)
}

/// The major breakers of several characters, but for `--`. Each is one thing, in either letter
/// case: `20` is no word of `a%20b`, and `b` is one.
const CODES: [&str; 16] = [
    "%2520", "%2526", "%20", "%21", "%26", "%28", "%29", "%2b", "%2c", "%3a", "%3b", "%3d", "%5b",
    "%5d", "%7c", "%0a",
];

/// What a word of an event is, by what is looked for.
#[derive(Clone, Copy)]
enum Cut {
    /// Words with a breaker between them, a phrase: the text is compared, where one of
    /// [`CODES`] is no more than its characters. `cmd.exe` is not in `%20cmd.exe`.
    Written,
    /// One word: the index has it, where [`CODES`] part words.
    Indexed,
    /// `TERM(x)` with a minor breaker: what stands between two major breakers. A word right
    /// after one of [`CODES`] is glued to it, as the text is compared too.
    Term,
}

impl Cut {
    /// What the module calls it, and the pattern of one word.
    // unproved(pending #5244)
    fn tokenizer(self) -> (&'static str, &'static str) {
        match self {
            Self::Written => (cuts::WRITTEN_NAME, cuts::WRITTEN),
            Self::Indexed => (cuts::INDEXED_NAME, cuts::INDEXED),
            Self::Term => (cuts::TERM_NAME, cuts::TERM),
        }
    }
}

/// A text without the backslashes that Splunk drops: each takes the character after it.
// unproved(pending #5244)
fn spoken(written: &str) -> String {
    let mut out = String::new();
    let mut rest = written.chars();
    while let Some(c) = rest.next() {
        out.push(if c == '\\' {
            rest.next().unwrap_or(c)
        } else {
            c
        });
    }
    out
}

/// An `IN` whose list, or whose field, is not known here.
// unproved(pending #5244)
fn unread_list(of: &Among) -> Boxed {
    let args = vec![Argument::Of(Term::text(&of.text)), Argument::Row];
    Boxed::new("IN", Why::Unresolved, args)
}

/// Whether a term of the window says from when events were indexed, or until when. `None` for
/// another one.
// unproved(pending #5244)
fn arrival(of: &When) -> Option<bool> {
    match of.word.as_str() {
        "_index_earliest" => Some(true),
        "_index_latest" => Some(false),
        _ => None,
    }
}

/// Whether a subsearch ends in a `return` of fields alone, none of them a word of the window or
/// one whose value is read as a search: `return 5 src, dest`.
// unproved(pending #5244)
fn returns_fields(of: &Pipeline) -> bool {
    of.stages.last().is_some_and(|last| {
        last.name == "return"
            && last.given.iter().all(|(name, given)| {
                name.is_none()
                    && given.split([' ', ',']).all(|word| {
                        !word.contains(['$', '=', '"', '`'])
                            && !matches!(word, "search" | "query")
                            && !super::read::is_when(word)
                    })
            })
    })
}

impl Lowering<'_> {
    /// The events in the window that `earliest=` and `latest=` set, for `search` or `tstats`, once
    /// the other terms are read.
    // unproved(pending #5244)
    pub(super) fn window(&mut self, table: Table, times: &[When], tstats: bool) -> Table {
        let inside: Vec<String> = std::mem::take(&mut self.timed)
            .into_iter()
            .filter(|(_, sure)| *sure || !times.is_empty())
            .map(|(text, _)| text)
            .collect();
        let (indexed, times): (Vec<&When>, Vec<&When>) =
            times.iter().partition(|t| t.word.starts_with("_index_"));
        // Of several with one word, the value that is greatest as a text counts, and for `tstats`
        // the last one (measured).
        let counts = |word: &str| {
            if tstats {
                return times.iter().rfind(|t| t.word == word).copied();
            }
            let same = times.iter().filter(|t| t.word == word);
            same.max_by(|a, b| a.value.cmp(&b.value)).copied()
        };
        let known = |t: &&When| matches!(t.word.as_str(), "earliest" | "latest");
        let (from, to) = if inside.is_empty() && times.iter().all(known) {
            let mut end = |word| counts(word).map(|t| self.end(t));
            (end("earliest"), end("latest"))
        } else {
            // What the others set, and those within the condition, and what they leave of these two,
            // only Splunk can say.
            let end = |name| Some(Self::unsaid(name, &times, &inside));
            (end("earliest"), end("latest"))
        };
        let between = |from: Option<Term>, to: Option<Term>| {
            let from = from.unwrap_or_else(|| Term::edge(true));
            Reach::Between(from, to.unwrap_or_else(Term::now))
        };
        if let [one] = indexed.as_slice()
            && times.is_empty()
            && inside.is_empty()
            && let Some(starts) = arrival(one)
        {
            let at = Some(self.end(one));
            let reach = if starts {
                between(at, None)
            } else {
                between(None, at)
            };
            let by = crate::words::Clock::Arrived;
            return table.with(|plan| plan.window_of(reach).clock(by));
        }
        let table = if from.is_some() || to.is_some() {
            table.with(|plan| plan.window_of(between(from, to)))
        } else {
            table
        };
        // Those of the time an event was indexed hold beside it, each of them (measured).
        let mut all = Vec::new();
        for one in indexed {
            let test = match arrival(one) {
                Some(starts) => {
                    let op = if starts { Op::Ge } else { Op::Lt };
                    is(table.read("_indextime"), op, self.end(one))
                }
                None => self.unread(&format!("{}{}", one.word, one.value), &one.at),
            };
            all.push(test.at(one.at.span, &one.at.via));
        }
        if all.is_empty() {
            return table;
        }
        table.with(|plan| plan.filter(Predicate::all(all)))
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// The time that a term of the window gives, or the box that asks Splunk for it.
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(*old(self), on, w, sc, of.value@) ==> worth(
                    w,
                    r,
                    sc,
                    terms::end_of(on, of.word@, of.value@),
                ),
    )]
    fn end(&mut self, of: &When) -> Term {
        proof_decl! { let ghost me = *self; }
        let read = self.moment(&of.value);
        proof_decl! { let ghost moved = read; }
        let time = match read {
            Some(time) => time,
            None => {
                let by = [of];
                proof! { assert(by@ =~= seq![of]); }
                let inside: [String; 0] = [];
                Self::unsaid(&of.word, &by, &inside)
            }
        };
        proof_decl! { let ghost bare = time; }
        let r = time.at(of.at.span, &of.at.via);
        proof! {
            assert forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(me, on, w, sc, of.value@) implies worth(
                w,
                r,
                sc,
                terms::end_of(on, of.word@, of.value@),
            ) by {
                if moved is None {
                    assert(worth(w, bare, sc, asked_word(w, of.word@, of.value@)));
                }
                lemma_dressed_worth(w, r, bare, sc, terms::end_of(on, of.word@, of.value@));
            }
        }
        r
    }

    /// An end of the window that is Splunk's to say, by the terms that set it and what sets it
    /// from within the condition. It is where those terms are, so that a nested search is kept.
    #[verus_spec(r =>
        ensures
            by@.len() == 1 && by@[0].word@ == name@ && inside@.len() == 0 ==> forall|
                w: World,
                sc: Scope,
            |
                admits(w.module, w.env) ==> #[trigger] worth(
                    w,
                    r,
                    sc,
                    asked_word(w, name@, by@[0].value@),
                ),
    )]
    fn unsaid(name: &str, by: &[&When], inside: &[String]) -> Term {
        let mut args: Vec<Argument> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= by@.len(),
                args@.len() == i,
                i > 0 && by@[0].word@ == name@ ==> is_text(args@[0], by@[0].value@),
            decreases by@.len() - i,
        ))]
        while i < by.len() {
            let t = by[i];
            let text = Term::text(&t.value);
            args.push(if t.word.as_str() == name {
                Argument::Of(text)
            } else {
                Argument::Named(t.word.clone(), text)
            });
            i += 1;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= inside@.len(),
                args@.len() == by@.len() + j,
                by@.len() > 0 && by@[0].word@ == name@ ==> is_text(args@[0], by@[0].value@),
            decreases inside@.len() - j,
        ))]
        while j < inside.len() {
            args.push(Argument::Of(Term::text(&inside[j])));
            j += 1;
        }
        // `@w` is another time in another run, so the start of the run is asked with it.
        args.push(Argument::Of(Term::now()));
        let mut of = Boxed::new(name, Why::Unsupported, args);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost made = of; }
        let of = Term::boxed(of);
        proof! {
            if by@.len() == 1 && by@[0].word@ == name@ && inside@.len() == 0 {
                assert forall|w: World, sc: Scope| admits(w.module, w.env) implies #[trigger] worth(
                    w,
                    of,
                    sc,
                    asked_word(w, name@, by@[0].value@),
                ) by {
                    lemma_asked_word(w, of, made, sc, name@, by@[0].value@);
                }
            }
        }
        if by.is_empty() {
            return of;
        }
        let (first, last) = (by[0], by[by.len() - 1]);
        let mut span = first.at.span;
        if last.at.span.end > span.end {
            span.end = last.at.span.end;
        }
        proof_decl! { let ghost bare = of; }
        let r = of.at(span, &first.at.via);
        proof! {
            if by@.len() == 1 && by@[0].word@ == name@ && inside@.len() == 0 {
                assert forall|w: World, sc: Scope| admits(w.module, w.env) implies #[trigger] worth(
                    w,
                    r,
                    sc,
                    asked_word(w, name@, by@[0].value@),
                ) by {
                    let v = asked_word(w, name@, by@[0].value@);
                    assert(worth(w, bare, sc, v));
                    lemma_dressed_worth(w, r, bare, sc, v);
                }
            }
        }
        r
    }
}

impl Lowering<'_> {
    /// A condition of `search`, at its place. What a search keeps is one.
    // unproved(pending #5237)
    pub(super) fn search_test(&mut self, of: &Asked, table: &Table) -> Predicate {
        let made = match &of.asks {
            Asks::All(all) => {
                Predicate::all(all.iter().map(|c| self.search_test(c, table)).collect())
            }
            Asks::Any(any) => {
                let loose = std::mem::replace(&mut self.loose, true);
                let any = any.iter().map(|c| self.search_test(c, table)).collect();
                self.loose = loose;
                Predicate::some_of(any)
            }
            Asks::Not(one) => {
                self.negated = !self.negated;
                let loose = std::mem::replace(&mut self.loose, true);
                let one = self.search_test(one, table);
                self.loose = loose;
                self.negated = !self.negated;
                Predicate::not(Predicate::settle(one))
            }
            Asks::Compare(compare) => self.compared(compare, &of.at, table),
            Asks::Among(among) => {
                let field = among.field.as_deref();
                if field.is_some_and(super::read::is_when) {
                    self.timed
                        .push((self.session.written(of.at.span).to_owned(), true));
                }
                self.among(among, &of.at, table)
            }
            Asks::Macro(called) => self.unsure(macro_box(called, vec![Argument::Row])),
            Asks::Rows(pipeline, written) => {
                self.subsearch(pipeline.as_ref(), written, &of.at, table)
            }
            Asks::Directive(directive) => self.directive(directive, &of.at, table),
            Asks::Unread(written) => self.unread(written, &of.at),
            // As `TERM( )` and `""`, it asks nothing (measured).
            Asks::Word(written) if matches!(written.as_str(), "TERM()" | "CASE()") => {
                Predicate::literal(Truth::True)
            }
            Asks::Word(written) => {
                let word = quoted(written).map_or(written.as_str(), |(inside, _)| inside);
                self.words(&spoken(word), table, false, Case::Ascii)
            }
        };
        made.at(of.at.span, &of.at.via)
    }

    /// `TERM(x)` and `CASE(x)`.
    // unproved(pending #5237)
    fn directive(&mut self, of: &Directive, at: &At, table: &Table) -> Predicate {
        let whole = of.is_term;
        match Self::inside(of) {
            // No word of an event has a major breaker in it, so Splunk finds nothing; `NOT TERM(a b)`
            // drops what has the phrase all the same (measured). Neither is a test of a word.
            Some(inside) if !(whole && is_cut(&inside)) => {
                if !whole {
                    return self.words(&inside, table, false, Case::Exact);
                }
                if !inside.contains(|c| MINOR.contains(c)) {
                    return self.words(&inside, table, false, Case::Ascii);
                }
                let term = self.words(&inside, table, true, Case::Ascii);
                // With a `*` it finds one or the other, by how the events were indexed (measured).
                let (start, end) = (inside.starts_with('*'), inside.ends_with('*'));
                if start && end || !(self.loose || start || end) {
                    return term;
                }
                // Under a `NOT` or an `OR` it finds what the phrase does (measured), and further
                // down too, unless Splunk moves it into the search that reads the index.
                let phrase = self.words(&inside, table, false, Case::Ascii);
                let only_splunk = self.unread(&of.text, at);
                Predicate::some_of(vec![term, Predicate::all(vec![phrase, only_splunk])])
            }
            _ => self.unread(&of.text, at),
        }
    }

    /// A test this lowering does not know, with every search nested in it.
    // unproved(pending #5237)
    fn unread(&mut self, written: &str, at: &At) -> Predicate {
        let args = vec![Argument::Of(Term::text(written)), Argument::Row];
        let boxed = Term::boxed(Boxed::new("search", Why::Unsupported, args));
        Predicate::truth(boxed.at(at.span, &at.via))
    }

    /// The text of a directive, without the quotes around it; `None` where a macro, a search, a
    /// quoted part makes it one that is not known here.
    // unproved(pending #5244)
    fn inside(of: &Directive) -> Option<String> {
        let written = of.inside.as_deref()?;
        let bare = written
            .strip_prefix('"')
            .and_then(|rest| rest.strip_suffix('"'))
            .unwrap_or(written);
        (!bare.contains(['"', '`'])).then(|| spoken(bare))
    }

    /// Words of the event's text.
    // unproved(pending #5244)
    fn words(&mut self, of: &str, table: &Table, large: bool, case: Case) -> Predicate {
        if of.chars().all(|c| c == '*') {
            return Predicate::literal(Truth::True);
        }
        let start = of.starts_with('*');
        let end = of.ends_with('*');
        let inner = of.trim_matches('*');
        // Splunk writes these two as others in its index, and a `*` between two
        // letters crosses words nobody lists.
        if inner.contains('*') || (start && end) && inner.chars().any(char::is_whitespace) {
            let mut args = vec![
                Argument::Of(table.read("_raw")),
                Argument::Of(Term::text(of)),
            ];
            if matches!(case, Case::Exact) {
                args.push(Argument::Of(Term::text("CASE")));
            }
            let mut name = Boxed::new("search", Why::Unsupported, args);
            name.reads = Some(Depends::Args);
            name.same_answer = Some(Repeats::Always);
            return self.unsure(name);
        }
        // White space alone is no word, and is looked for as it is (measured).
        if start && end || inner.chars().all(char::is_whitespace) {
            return is(
                table.read("_raw"),
                Op::Contains(Choice::of(case)),
                Term::text(inner),
            );
        }
        let part = match (start, end) {
            (true, _) => WordPart::Suffix,
            (_, true) => WordPart::Prefix,
            _ => WordPart::Whole,
        };
        let cut = if large {
            Cut::Term
        } else if !start && inner.chars().all(in_word) {
            // With a `*` before it, a word would be found at the end of a code.
            Cut::Indexed
        } else {
            Cut::Written
        };
        let (name, pattern) = cut.tokenizer();
        self.session.tokenizer(name, pattern);
        is(
            table.read("_raw"),
            Op::Word(Choice::of(case), Choice::of(name), part),
            Term::text(inner),
        )
    }

    // unproved(pending #5237)
    fn compared(&mut self, of: &Compare, at: &At, table: &Table) -> Predicate {
        // A box at its place, so that a search nested in the value is kept.
        let refused = |this: &mut Self| this.unread(&of.text, at);
        let field = of.field.as_deref();
        let (Some(field), Some(written)) = (
            field.and_then(|name| self.compared_field(name, table)),
            &of.value,
        ) else {
            return refused(self);
        };
        if of.is_time {
            self.timed.push((of.text.clone(), true));
            return refused(self);
        }
        let written = match written {
            Given::Written(written) => written,
            Given::Unread(_) => return self.unread(&of.text, at),
            Given::Macro(_) | Given::List => return refused(self),
        };
        if loose_backslash(written) {
            return refused(self);
        }
        match of.sign {
            Some(sign) => signed(field, sign, &value(written), self.negated),
            None => refused(self),
        }
    }

    /// `field IN (a, b*)`.
    // unproved(pending #5237)
    fn among(&mut self, of: &Among, at: &At, table: &Table) -> Predicate {
        let field = of
            .field
            .as_deref()
            .filter(|name| !super::read::is_when(name));
        let (Some((name, field)), Some(list)) = (
            field.and_then(|name| Some((name, self.compared_field(name, table)?))),
            &of.values,
        ) else {
            // At its place, so that a search in the list is kept.
            let boxed = Term::boxed(unread_list(of));
            return Predicate::truth(boxed.at(at.span, &at.via));
        };
        let mut texts = Vec::new();
        let mut numbers = Vec::new();
        let mut globs = Vec::new();
        let mut rest = Vec::new();
        for (one, at) in list {
            let written = match one {
                Given::Written(written) if !loose_backslash(written) => written,
                Given::Macro(called) => {
                    // Two fields may ask the same macro, and each has its own answer.
                    let args = vec![Argument::Row, Argument::Of(Term::text(name))];
                    rest.push(self.unsure(macro_box(called, args)));
                    continue;
                }
                // A value that only Splunk can say of is one too.
                Given::Written(written) | Given::Unread(written) => {
                    let args = vec![
                        Argument::Of(Term::text(written)),
                        Argument::Row,
                        Argument::Of(Term::text(name)),
                    ];
                    let boxed = Term::boxed(Boxed::new("search", Why::Unsupported, args));
                    rest.push(Predicate::truth(boxed.at(at.span, &at.via)));
                    continue;
                }
                // A list holds no list.
                Given::List => {
                    rest.push(self.unsure(unread_list(of)));
                    continue;
                }
            };
            match value(written) {
                Value::Number(n, _) => numbers.push(n),
                Value::Text(t) => texts.push(Term::text(&t)),
                Value::Glob(g, _) if g != "*" => globs.push(Term::text(&g)),
                other => rest.push(equal(field.again(), &other)),
            }
        }
        let mut all = Vec::new();
        if !texts.is_empty() {
            let op = Op::Eq(Some(any_case()));
            all.push(Predicate::test(field.again(), op, texts, Truth::False).converted(As::Str));
        }
        if !numbers.is_empty() {
            let op = Op::Eq(Some(any_case()));
            all.push(Predicate::test(field.again(), op, numbers, Truth::False).converted(As::Auto));
        }
        if !globs.is_empty() {
            let op = Op::Glob(any_case(), Wildcards::Star);
            all.push(Predicate::test(field, op, globs, Truth::False).converted(As::Str));
        }
        all.extend(rest);
        match all.pop() {
            Some(one) if all.is_empty() => one,
            Some(one) => {
                all.push(one);
                Predicate::some_of(all)
            }
            None => Predicate::literal(Truth::False),
        }
    }

    /// `[ … | fields a, b ]`: the rows a subsearch gives are the condition, one
    /// `or` the other, each with all its fields.
    // unproved(pending #5244)
    fn subsearch(
        &mut self,
        pipeline: Option<&Pipeline>,
        written: &str,
        at: &At,
        table: &Table,
    ) -> Predicate {
        let Some(pipeline) = pipeline else {
            return Predicate::literal(Truth::False);
        };
        let inner = self.pipeline(pipeline);
        let names: Vec<String> = inner
            .columns
            .names()
            .iter()
            .filter(|n| !n.starts_with('_'))
            .cloned()
            .collect();
        let text = inner
            .columns
            .names()
            .iter()
            .any(|n| matches!(n.as_str(), "search" | "query"));
        let when = inner
            .columns
            .names()
            .iter()
            .any(|n| super::read::is_when(n));
        if when || text || (!inner.closed && !returns_fields(pipeline)) {
            self.timed.push((written.to_owned(), when));
        }
        if !inner.closed || text || when || names.is_empty() {
            // Its fields are the condition's, and the search does not say them.
            let mut unknown = Boxed::new(
                "subsearch",
                Why::Dynamic,
                vec![Argument::Of(Term::text(written)), Argument::Row],
            );
            unknown.same_answer = Some(Repeats::Run);
            return Predicate::truth(Term::boxed(unknown).at(at.span, &at.via));
        }
        let limit = Limit::by(Who::Default, MOST_OF_A_SUBSEARCH);
        let order = inner.running(self.session.profile);
        let most = inner.plan.keep(limit, Keys::None, order);
        self.slow();
        let name = self.fresh("subsearch");
        let rows = self.session.plan(&name, most, true);

        let mut fields = Vec::new();
        let mut params = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let param = format!("p{i}");
            let there = self.field(name, table);
            let column = inner.columns.get(name);
            let mut here = Term::field(&own(name), None);
            if column.is_some_and(|c| c.kind == Kind::Time) {
                here = super::table::seconds(here);
            }
            // The value is written into the search in quotes, where a `*` is
            // still a wildcard and an address with a length still a network.
            let safe = Term::call(
                "replace",
                vec![here.again(), Term::text("\\"), Term::text("\\\\")],
            )
            .with("case", Case::Exact)
            .with("lists", "each");
            let value = || Term::param(&param);
            let hit = Predicate::some_of(vec![
                Predicate::not(Predicate::present(here.again())),
                glob(value(), safe),
                Predicate::all(vec![
                    is(
                        here.again(),
                        Op::Contains(Choice::of(Case::Exact)),
                        Term::text("/"),
                    ),
                    is(value(), Op::Cidr, here),
                ]),
            ]);
            fields.push(hit);
            params.push((param, there.plain()));
        }
        let some = names
            .iter()
            .map(|n| Predicate::present(Term::field(&own(n), None)))
            .collect();
        fields.insert(0, Predicate::some_of(some));
        let hits = rows.filter(Predicate::all(fields)).group(
            Keys::None,
            vec![Aggregate::new("hits", Agg::Rows)],
            OnEmpty::Row,
        );
        let params = params
            .into_iter()
            .map(|(name, term)| {
                crate::form::list(vec![
                    crate::form::text(&name),
                    crate::form::Value::json(term),
                ])
            })
            .collect();
        let hits = Term::scalar(hits, "hits").with("params", crate::form::list(params));
        is(hits, Op::Gt, whole(0))
    }

    /// A subsearch stops after a minute, and its caller reads what it had.
    pub(super) fn slow(&mut self) {
        self.note(
            "seconds of a subsearch",
            60,
            "A subsearch that runs longer is stopped, and the search goes on with the rows it had \
             (limits.conf, maxtime).",
        );
    }

    /// The rows of a `where` that a generating command takes, over a table.
    // unproved(pending #5244)
    pub(super) fn kept(&mut self, table: Table, terms: Option<&Search>) -> Table {
        let Some(terms) = terms.and_then(|t| t.terms.as_ref()) else {
            return table;
        };
        let test = self.search_test(terms, &table);
        table.with(|plan| plan.filter(test))
    }
}

/// No order: whoever reads it takes any.
pub(super) fn any_order() -> Choice<Order> {
    Choice::of(Order::default())
}
