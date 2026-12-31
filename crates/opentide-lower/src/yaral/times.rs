//! `timestamp.*`: the part or the text of a time, and a time zone.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Part};

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::dates::zone_text;
use super::funcs::string_of;
use super::{Ctx, Lowering};
use crate::form::{Constant, Duration, Op, Predicate, Term, Why};
use crate::words::Truth;

impl Lowering<'_, '_> {
    /// The week of a time given in seconds: its number, or the day that it begins on. What
    /// else the functions of a time give is made in [`super::dates`].
    // unproved(pending #5246)
    pub(super) fn of_week(
        &mut self,
        expr: &Part,
        name: &str,
        args: &[(Option<&str>, &Part)],
        ctx: Ctx,
        depth: u32,
        place: ByteSpan,
    ) -> Option<Term> {
        let call_of = |name: &str, args: Vec<Term>| Term::call(name, args).at(place, &[]);
        let (of, rest) = args.split_first()?;
        let mut rest = rest.iter().map(|(_, a)| string_of(a));
        let begins = name == "timestamp.get_timestamp";
        if begins && rest.next()?? != "WEEK" {
            return None;
        }
        let zone = match rest.next() {
            Some(zone) => zone_of(&zone?)?,
            None => "GMT".to_owned(),
        };
        // An argument more than the page's is a box with all of them.
        if rest.next().is_some() {
            return None;
        }
        let is_whole = matches!(of.1.is, Kind::Int(_));
        let of = self.value(of.1, ctx, depth + 1);
        let whole = of.again();
        let time = call_of("cast", vec![of])
            .with("to", "time")
            .with("unit", "1s");
        let made = if begins {
            // The Sunday its week starts on, by the zone's own calendar.
            crate::zone::ahead(&zone)?;
            let seven = Term::constant(Constant::Int(7)).at(place, &[]);
            let day = Term::constant(Constant::Duration(Duration::seconds(86_400)));
            let weekday = call_of("date_part", vec![time.again()])
                .with("part", "weekday")
                .with("zone", zone.as_str());
            let days = call_of("modulo", vec![weekday, seven]).with("result", "truncate");
            let whole_days = call_of("multiply", vec![days, day.at(place, &[])]);
            call_of(
                "format_time",
                vec![call_of("subtract", vec![time, whole_days])],
            )
            .with("format", "%F")
            .with("zone", zone.as_str())
        } else {
            // Weeks begin on Sunday, and days before the first are in week 0.
            let number = call_of("format_time", vec![time])
                .with("format", "%U")
                .with("zone", zone.as_str());
            call_of("cast", vec![number]).with("to", "int")
        };
        // "An integer representing the number of seconds past Unix epoch": no
        // page says what another value gives, which is the box of the call.
        if is_whole {
            return Some(made);
        }
        let kind = call_of("type_of", vec![whole]);
        let is_int = Predicate::test(
            kind,
            Op::Eq(None),
            vec![Term::text("int").at(place, &[])],
            Truth::False,
        )
        .at(place, &[]);
        let other = self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        Some(Term::choose(vec![(is_int, made)], Some(other)).at(place, &[]))
    }
}

/// A time zone as the MIR writes it: a name of the IANA database, or an offset
/// from UTC, `(+|-)H[H][:M[M]]`. Google says that `EST` and `PST` are none
/// (<https://cloud.google.com/chronicle/docs/yara-l/functions>).
// unproved(vendor): which texts are a name of the database is its table; the meaning names the
// answer `zone_text`, and the tests of it below hold it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(zone) => zone_text(written@) == Some(zone@),
            None => zone_text(written@) is None,
        },
)]
pub(super) fn zone_of(written: &str) -> Option<String> {
    let named = crate::zone::is_name(written)
        && (written == "UTC" || written == "GMT" || written.contains('/'));
    crate::zone::offset(written).or_else(|| named.then(|| written.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::zone_of;

    #[test]
    fn a_zone_is_written_as_the_mir_has_it() {
        assert_eq!(zone_of("-8").as_deref(), Some("-08:00"));
        assert_eq!(zone_of("+5:30").as_deref(), Some("+05:30"));
        assert_eq!(zone_of("GMT").as_deref(), Some("GMT"));
        assert_eq!(zone_of("Europe/London").as_deref(), Some("Europe/London"));
        for of in ["PST", "EST", "CET", "GMT-8", ""] {
            assert_eq!(zone_of(of), None, "{of}");
        }
    }
}
