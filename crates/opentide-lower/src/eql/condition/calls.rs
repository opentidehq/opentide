//! A function or a field as a condition.

#[cfg(verus_keep_ghost)]
use super::connected::answers;
use super::{Cond, Lower, all_texts, is_field, literals_of, reads_a_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked};
use crate::eql::value::Literal;
use crate::form::{Op, Predicate, Term};
use crate::index::{in_networks, test};
use crate::texts::address::{addressed, as_own};
use crate::words::{Case, Truth, Wildcards};
use opentide_eql::reading::Expr;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::Says;
use vstd::prelude::*;

/// A pattern of the index as the module writes one: `\` before any character is
/// that character, and at the end itself.
fn escapes(pattern: &str) -> String {
    let mut out = String::new();
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some(c @ ('*' | '?' | '\\')) => out.extend(['\\', c]),
                Some(c) => out.push(c),
                None => out.push_str(r"\\"),
            },
            c => out.push(c),
        }
    }
    out
}

impl Lower<'_> {
    /// A function as a condition.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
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
        let first_is_field = args.first().is_some_and(is_field);
        let literals = literals_of(args.get(1..).unwrap_or_default());
        let texts = literals.and_then(all_texts);
        let script = !(first_is_field && args.iter().skip(1).all(|n| !reads_a_field(n)));
        self.start(script);
        let holds = self.call_holds(name, folded, args, texts.as_deref());
        let of = self.answered(holds, true);
        self.of_constants(of, &args.iter().collect::<Vec<_>>(), false)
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

    /// Whether what a call asks holds. `texts` has the arguments after the first,
    /// where each is a text.
    // unproved(pending #5241)
    pub(super) fn call_holds(
        &mut self,
        name: &str,
        folded: bool,
        args: &[Expr],
        texts: Option<&[String]>,
    ) -> Predicate {
        let script = self.reads.script.is_some();
        let case = if folded { self.folds() } else { Case::Exact };
        // The index reads the text that comes of a call, as a pattern too.
        if texts.is_none() && !script {
            return self.boxed_call(name, args);
        }
        // A script finds an empty text in none.
        if name == "stringContains"
            && script
            && let ([of, ..], Some(texts)) = (args, texts)
            && !texts.is_empty()
            && texts.iter().all(String::is_empty)
        {
            self.s
                .leave_out(of.at, "a script finds an empty text in none");
            return Predicate::literal(Truth::False);
        }
        // The index reads more networks than a module, `fe80::1%eth0`, and is asked.
        if name == "cidrMatch"
            && let ([of, ..], Some(networks)) = (args, texts)
            && !networks.is_empty()
            && networks.iter().all(|n| addressed(&as_own(n)))
        {
            let of = self.value(of).term;
            return in_networks(&of, networks.to_vec(), true);
        }
        if (name == "startsWith" || name == "endsWith" || name == "stringContains")
            && let [of, what] = args
        {
            let of = self.value(of).term;
            // The index is asked for a pattern with the text in it, whose
            // wildcards it reads.
            if name != "startsWith"
                && !script
                && let Some([text]) = texts
                && text.contains(['*', '?', '\\'])
            {
                let end = if name == "endsWith" { "" } else { "*" };
                let pattern = escapes(&format!("*{text}{end}"));
                let op = Op::Glob(case.into(), Wildcards::StarMark);
                return test(of, op, vec![Term::text(&pattern)]);
            }
            let op = if name == "startsWith" {
                Op::Prefix(case.into())
            } else if name == "endsWith" {
                Op::Suffix(case.into())
            } else {
                Op::Contains(case.into())
            };
            let what = self.value(what).term;
            return test(of, op, vec![what]);
        }
        self.boxed_call(name, args)
    }

    /// A call as a condition that a box says.
    // unproved(pending #5241)
    fn boxed_call(&mut self, name: &str, args: &[Expr]) -> Predicate {
        for arg in args {
            self.value(arg);
        }
        self.boxed_part(name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_backslash_in_a_pattern_takes_the_next_character() {
        assert_eq!(escapes(r"*y\z"), "*yz");
        assert_eq!(escapes(r"*y\\z\*"), r"*y\\z\*");
        assert_eq!(escapes(r"*y\"), r"*y\\");
    }
}
