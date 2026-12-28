//! A function or a field as a condition.

#[cfg(verus_keep_ghost)]
use super::connected::answers;
use super::{Cond, Lower, is_field, reads_a_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
use crate::form::{Op, Predicate, Term};
use crate::glob::{Mark, like};
use crate::index::{in_networks, test};
use crate::texts::address::{addressed, as_own};
use crate::words::{Case, Truth};
use opentide_eql::reading::{Expr, Says};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

/// The parts of a pattern of the index: `*` and `?` are wildcards, and `\`
/// before any character is that character, and at the end itself.
fn marks(pattern: &str) -> Vec<Mark> {
    let all = characters(pattern);
    let mut out: Vec<Mark> = Vec::new();
    let mut i = 0;
    while i < all.len() {
        let mut c = all[i];
        let mut wild = true;
        if c == '\\' && i + 1 < all.len() {
            i += 1;
            c = all[i];
            wild = false;
        }
        out.push(match c {
            '*' if wild => Mark::Run,
            '?' if wild => Mark::One,
            c => {
                let mut one = String::new();
                one.push(c);
                Mark::Is(one)
            }
        });
        i += 1;
    }
    out
}

/// Whether a pattern of the index reads a character of a text as more than itself.
fn has_marks(text: &str) -> bool {
    let all = characters(text);
    let mut i = 0;
    while i < all.len() {
        if all[i] == '*' || all[i] == '?' || all[i] == '\\' {
            return true;
        }
        i += 1;
    }
    false
}

/// The texts of the arguments after the first, where each is a text.
fn texts_from(args: &[Expr]) -> Option<Vec<String>> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        let Says::Text(text) = &args[i].says else {
            return None;
        };
        all.push(text.clone());
        i += 1;
    }
    Some(all)
}

/// Whether an argument after the first reads a field.
fn later_reads(args: &[Expr]) -> bool {
    let mut i = 1;
    while i < args.len() {
        if reads_a_field(&args[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a network is one that only Elasticsearch reads, `fe80::1%eth0`.
fn odd_network(args: &[Expr]) -> bool {
    let mut i = 1;
    while i < args.len() {
        if let Says::Text(text) = &args[i].says
            && !addressed(&as_own(text))
        {
            return true;
        }
        i += 1;
    }
    false
}

impl Lower<'_> {
    /// What Elasticsearch asks in the place of an argument: without a `+` before
    /// it, and without `string()` of a text field.
    fn bared<'e>(&self, node: &'e Expr) -> &'e Expr {
        match &node.says {
            Says::Signed { minus: false, of } => self.bared(of),
            Says::Call { name, args, .. } if name == "string" && args.len() == 1 => {
                let of = self.bared(&args[0]);
                match &of.says {
                    Says::Field { name, .. } if self.ty(self.stands_for(name)) == Ty::Text => of,
                    _ => node,
                }
            }
            _ => node,
        }
    }

    /// A function as a condition.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Call { name: n, folded: f, args: a } && n@ == name@
                    && f == folded && a@ == args@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    pub(super) fn called(&mut self, name: &str, folded: bool, args: &[Expr]) -> Cond {
        // Elasticsearch refuses another function here, and other counts of arguments.
        let network = name == "cidrMatch";
        let known =
            network || name == "startsWith" || name == "endsWith" || name == "stringContains";
        if !known || args.len() < 2 || (!network && args.len() != 2) {
            return self.boxed_call(name, folded, args, false);
        }
        let first = self.bared(&args[0]);
        let texts = texts_from(args);
        if network && is_field(first) && texts.is_none() {
            return self.boxed_call(name, folded, args, false);
        }
        let odd = network && odd_network(args);
        match &first.says {
            // What no index has gives no answer, also where the rest is a box.
            Says::Field { .. } if odd || (texts.is_none() && !later_reads(args)) => {
                self.boxed_call(name, folded, args, true)
            }
            Says::Field { .. } if texts.is_some() => {
                let texts = texts.unwrap_or_default();
                self.start(false);
                let holds = self.index_holds(name, folded, first, &args[1], &texts);
                self.answered(holds, true)
            }
            Says::Unnamed(_) => self.boxed_call(name, folded, args, false),
            _ if odd => self.boxed_call(name, folded, args, false),
            _ => self.script_call(name, folded, args, texts.as_deref()),
        }
    }

    /// A field as a condition.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            node.says is Field,
            old(self).asking == node.at,
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, *node))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, *node)),
    )]
    pub(super) fn field_holds(&mut self, node: &Expr) -> Cond {
        self.start(false);
        let of = self.value(node).term;
        let holds = test(of, Op::Eq(None), vec![Literal::Bool(true).term()]);
        self.answered(holds, true)
    }

    /// Whether what the index is asked of a field and some texts holds. `what`
    /// is the first of the texts as the query writes it.
    fn index_holds(
        &mut self,
        name: &str,
        folded: bool,
        first: &Expr,
        what: &Expr,
        texts: &[String],
    ) -> Predicate {
        let of = self.value(first).term;
        // The index reads more networks than a module, and was asked of those.
        if name == "cidrMatch" {
            return in_networks(&of, texts.to_vec(), true);
        }
        let case = if folded { Case::Ascii } else { Case::Exact };
        // For these the index is asked for a pattern with the text in it, whose
        // wildcards it reads.
        if name != "startsWith" && has_marks(&texts[0]) {
            let mut pattern = vec![Mark::Run];
            let mut of_text = marks(&texts[0]);
            pattern.append(&mut of_text);
            if name != "endsWith" {
                pattern.push(Mark::Run);
            }
            return like(&of, &pattern, case);
        }
        let op = if name == "startsWith" {
            Op::Prefix(case.into())
        } else if name == "endsWith" {
            Op::Suffix(case.into())
        } else {
            Op::Contains(case.into())
        };
        let what = self.value(what).term;
        test(of, op, vec![what])
    }

    /// A call that a box says. `nothing` says that it has no answer where every
    /// field it reads is optional and without a mapping.
    fn boxed_call(&mut self, name: &str, folded: bool, args: &[Expr], nothing: bool) -> Cond {
        self.start(false);
        let holds = self.boxed_predicate(name, folded, args);
        let of = self.answered(holds, nothing);
        // A box holds also where the condition has no answer.
        Cond {
            safe: of.has.is_none(),
            ..of
        }
    }

    /// The box of a call, after what its arguments read.
    fn boxed_predicate(&mut self, name: &str, folded: bool, args: &[Expr]) -> Predicate {
        let mut i = 0;
        while i < args.len() {
            self.value(&args[i]);
            i += 1;
        }
        let mut full = name.to_owned();
        if folded {
            full.push('~');
        }
        self.boxed_part(&full)
    }

    /// A condition that a script computes.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope|
                #![trigger answers(w, r, at, meaning::conditions::script_call(q, node))]
                (node.says matches Says::Call { name: n, folded: f, args: a } && n@ == name@
                    && f == folded && a@ == args@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    ==> answers(w, r, at, meaning::conditions::script_call(q, node)),
    )]
    fn script_call(
        &mut self,
        name: &str,
        folded: bool,
        args: &[Expr],
        texts: Option<&[String]>,
    ) -> Cond {
        self.start(true);
        let holds = self.script_holds(name, folded, args, texts);
        let of = self.answered(holds, true);
        self.of_constants(of, &args.iter().collect::<Vec<_>>(), false)
    }

    /// Whether what a script asks of the values of a call holds.
    // unproved(pending #5241)
    fn script_holds(
        &mut self,
        name: &str,
        folded: bool,
        args: &[Expr],
        texts: Option<&[String]>,
    ) -> Predicate {
        // A script finds an empty text in none.
        if name == "stringContains"
            && let Some(texts) = texts
            && texts.iter().all(String::is_empty)
        {
            self.value(&args[0]);
            self.s
                .leave_out(args[0].at, "a script finds an empty text in none");
            return Predicate::literal(Truth::False);
        }
        if name == "cidrMatch" {
            let Some(networks) = texts else {
                return self.boxed_predicate(name, folded, args);
            };
            let of = self.value(&args[0]).term;
            return in_networks(&of, networks.to_vec(), true);
        }
        let mut of = self.value(&args[0]).term;
        let op = if name == "startsWith" {
            Op::Prefix(Case::Exact.into())
        } else if name == "endsWith" {
            Op::Suffix(Case::Exact.into())
        } else {
            Op::Contains(Case::Exact.into())
        };
        let mut what = self.value(&args[1]).term;
        // With `~` a script writes both in lower case, as Java does.
        if folded {
            of = Term::call("lower", vec![of]).with("case", Case::Full);
            what = Term::call("lower", vec![what]).with("case", Case::Full);
        }
        test(of, op, vec![what])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::glob::written;

    #[test]
    fn a_backslash_in_a_pattern_takes_the_next_character() {
        for (pattern, as_written) in [
            (r"*y\z", "*yz"),
            (r"*y\\z\*", r"*y\\z\*"),
            (r"*y\", r"*y\\"),
            (r"a?\?", r"a?\?"),
        ] {
            assert_eq!(written(&marks(pattern)), as_written);
        }
    }
}
