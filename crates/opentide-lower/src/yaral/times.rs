//! `timestamp.*`: the part or the text of a time, and a time zone.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Part};

use super::funcs::string_of;
use super::{Ctx, Lowering};
use crate::form::{Constant, Duration, Op, Predicate, Term, Why};
use crate::words::Truth;

impl Lowering<'_, '_> {
    /// The part, or the text, of a time given in seconds.
    // unproved(pending #5246)
    pub(super) fn of_time(
        &mut self,
        expr: &Part,
        name: &str,
        args: &[(Option<&str>, &Part)],
        ctx: Ctx,
        depth: u32,
        place: ByteSpan,
    ) -> Option<Term> {
        let call_of = |name: &str, args: Vec<Term>| Term::call(name, args).at(place, &[]);
        let int = |n: i64| Term::constant(Constant::Int(n)).at(place, &[]);
        let (of, rest) = args.split_first()?;
        let mut rest = rest.iter().map(|(_, a)| string_of(a));
        let format = if name == "timestamp.get_timestamp" {
            match rest.next() {
                Some(format) => Some(format?),
                None => Some("%F %T".to_owned()),
            }
        } else {
            None
        };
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
        let part = |part: &str| {
            call_of("date_part", vec![time.again()])
                .with("part", part)
                .with("zone", zone.as_str())
        };
        let written = |format: &str| {
            call_of("format_time", vec![time.again()])
                .with("format", format)
                .with("zone", zone.as_str())
        };
        let made = match name {
            "timestamp.get_date" => written("%Y-%m-%d"),
            "timestamp.get_hour" => part("hour"),
            "timestamp.get_minute" => part("minute"),
            // Sunday is 1; the core's Monday is 1.
            "timestamp.get_day_of_week" => call_of(
                "add",
                vec![
                    call_of("modulo", vec![part("weekday"), int(7)]).with("result", "truncate"),
                    int(1),
                ],
            ),
            // Weeks begin on Sunday, and days before the first are in week 0.
            "timestamp.get_week" => call_of("cast", vec![written("%U")]).with("to", "int"),
            _ => match format?.as_str() {
                "DATE" => written("%F"),
                "YEAR" => written("%Y"),
                "SECOND" => written("%F %T"),
                "MINUTE" => written("%F %H:%M"),
                "HOUR" => written("%F %H"),
                "MONTH" => written("%Y-%m"),
                // The Sunday its week starts on, by the zone's own calendar.
                "WEEK" => {
                    crate::zone::ahead(&zone)?;
                    let day = Term::constant(Constant::Duration(Duration::seconds(86_400)));
                    let days =
                        call_of("modulo", vec![part("weekday"), int(7)]).with("result", "truncate");
                    let whole_days = call_of("multiply", vec![days, day.at(place, &[])]);
                    call_of(
                        "format_time",
                        vec![call_of("subtract", vec![time, whole_days])],
                    )
                    .with("format", "%F")
                    .with("zone", zone.as_str())
                }
                other if plain_format(other) => written(other),
                _ => return None,
            },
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

/// Whether GoogleSQL and `strftime` read each element of a format alike.
fn plain_format(format: &str) -> bool {
    let mut chars = format.chars();
    while let Some(c) = chars.next() {
        if c == '%'
            && !chars
                .next()
                .is_some_and(|c| "aAbBdeFHIjmMpRSTuUwWyY%".contains(c))
        {
            return false;
        }
    }
    true
}

/// A time zone as the MIR writes it: a name of the IANA database, or an offset
/// from UTC, `(+|-)H[H][:M[M]]`. Google says that `EST` and `PST` are none
/// (<https://cloud.google.com/chronicle/docs/yara-l/functions>).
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
