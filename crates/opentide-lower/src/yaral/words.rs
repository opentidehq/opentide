//! A grouped field of Search (`ip`, `hostname`, …): the word that stands for
//! several fields, and their table.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Part};
use vstd::prelude::*;

use super::compare::Compare;
use super::fields::{self, Raw};
use super::funcs::string_of;
use super::{Ctx, Lowering};
use crate::form::{Op, Predicate, Term};
use crate::words::Truth;

impl Lowering<'_, '_> {
    /// A grouped field of Search (`ip = "1.2.3.4"`): any of its fields. Only
    /// `=` and `!=` with a text that is not empty, the group on the left.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    pub(super) fn grouped(
        &mut self,
        left: &Part,
        right: &Part,
        op: Compare,
        nocase: bool,
        ctx: Ctx,
        at: ByteSpan,
    ) -> Option<Predicate> {
        if ctx == Ctx::Grouped {
            return None;
        }
        let Kind::Word(name) = &left.is else {
            return None;
        };
        let fields = grouped_fields(name)?;
        // What an empty text finds in a group is on no page, so it is compared
        // as any word that stands alone is: with a box.
        let value = string_of(right).filter(|text| !text.is_empty())?;
        let negated = match op {
            Compare::Eq => false,
            Compare::Ne => true,
            _ => return None,
        };
        let input = self.input_named("")?;
        let place = self.session.place(at);
        let mut tests = Vec::new();
        for field in fields {
            let raw: Vec<Raw> = field.split('.').map(|n| Raw::Name(n.to_owned())).collect();
            let path = fields::walk(fields::Root::Event, &raw);
            let column = if path.repeats() {
                let made = self.levels(input, &path, place, ctx)?;
                let mut body = Predicate::test(
                    made.leaf,
                    Op::Eq(self.case_of(nocase, Some(&value))),
                    vec![Term::text(&value).at(place, &[])],
                    Truth::False,
                )
                .at(place, &[]);
                for (list_term, element) in made.levels.into_iter().rev() {
                    body = Predicate::some(list_term, &element, body).at(place, &[]);
                }
                tests.push(body);
                continue;
            } else {
                self.column(input, &path, false, at, ctx)
            };
            tests.push(
                Predicate::test(
                    column,
                    Op::Eq(self.case_of(nocase, Some(&value))),
                    vec![Term::text(&value).at(place, &[])],
                    Truth::False,
                )
                .at(place, &[]),
            );
        }
        let any = Predicate::some_of(tests);
        Some(if negated {
            Predicate::not(Predicate::settle(any.at(place, &[])).at(place, &[]))
        } else {
            any
        })
    }
}

/// The fields a grouped field of Search stands for, as the search syntax
/// reference lists them.
pub(super) fn grouped_fields(name: &str) -> Option<&'static [&'static str]> {
    Some(match name.to_ascii_lowercase().as_str() {
        "domain" => &[
            "about.administrative_domain",
            "about.asset.network_domain",
            "network.dns.questions.name",
            "network.dns_domain",
            "principal.administrative_domain",
            "principal.asset.network_domain",
            "target.administrative_domain",
            "target.asset.hostname",
            "target.asset.network_domain",
            "target.hostname",
        ],
        "email" => &[
            "intermediary.user.email_addresses",
            "network.email.from",
            "network.email.to",
            "principal.user.email_addresses",
            "security_result.about.user.email_addresses",
            "target.user.email_addresses",
        ],
        "file_path" => &[
            "principal.file.full_path",
            "principal.process.file.full_path",
            "principal.process.parent_process.file.full_path",
            "target.file.full_path",
            "target.process.file.full_path",
            "target.process.parent_process.file.full_path",
        ],
        "hash" => &[
            "about.file.md5",
            "about.file.sha1",
            "about.file.sha256",
            "principal.process.file.md5",
            "principal.process.file.sha1",
            "principal.process.file.sha256",
            "security_result.about.file.sha256",
            "target.file.md5",
            "target.file.sha1",
            "target.file.sha256",
            "target.process.file.md5",
            "target.process.file.sha1",
            "target.process.file.sha256",
        ],
        "hostname" => &[
            "intermediary.hostname",
            "observer.hostname",
            "principal.asset.hostname",
            "principal.hostname",
            "src.asset.hostname",
            "src.hostname",
            "target.asset.hostname",
            "target.hostname",
        ],
        "ip" => &[
            "intermediary.ip",
            "observer.ip",
            "principal.artifact.ip",
            "principal.asset.ip",
            "principal.ip",
            "src.artifact.ip",
            "src.asset.ip",
            "src.ip",
            "target.artifact.ip",
            "target.asset.ip",
            "target.ip",
        ],
        "namespace" => &["principal.namespace", "src.namespace", "target.namespace"],
        "process_id" => &[
            "principal.process.parent_process.pid",
            "principal.process.parent_process.product_specific_process_id",
            "principal.process.pid",
            "principal.process.product_specific_process_id",
            "target.process.parent_process.pid",
            "target.process.parent_process.product_specific_process_id",
            "target.process.pid",
            "target.process.product_specific_process_id",
        ],
        "user" => &[
            "about.user.userid",
            "observer.user.userid",
            "principal.user.user_display_name",
            "principal.user.userid",
            "principal.user.windows_sid",
            "src.user.userid",
            "target.user.user_display_name",
            "target.user.userid",
            "target.user.windows_sid",
        ],
        _ => return None,
    })
}
