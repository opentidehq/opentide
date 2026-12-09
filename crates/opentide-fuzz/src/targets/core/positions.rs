//! Positions: byte offsets and LSP positions, whose columns count UTF-16
//! units. A reference reads the text a character at a time and every
//! conversion is held to it, with and without a line table.

use arbitrary::{Result, Unstructured};
use opentide_core::{
    ByteSpan, LineIndex, Position, char_offset, line_index_installed, offset_to_position,
    position_to_offset, scans_from_the_start, span_to_range, utf16_len, utf16_prefix,
    utf16_to_points, with_line_index,
};

use crate::input::text;
use crate::oracles::{self, budgets};

/// The longest text read: the reference is a pass over it for each offset.
const MAX_TEXT: usize = 1536;

/// The position of the char boundary at or before `offset`, by reading the
/// text as LSP 3.17 does: a line ends at `\n`, `\r\n` or a lone `\r`, the
/// column counts the UTF-16 units since the last break, and the offset between
/// a `\r` and its `\n` is no position: it reads as the start of the `\r`.
fn position_by_hand(text: &str, offset: usize) -> Position {
    let mut end = text.floor_char_boundary(offset.min(text.len()));
    if text[..end].ends_with('\r') && text[end..].starts_with('\n') {
        end -= 1;
    }
    let (mut line, mut column) = (0u32, 0u32);
    let mut chars = text[..end].chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\n' => {
                line += 1;
                column = 0;
            }
            '\r' => {
                // The `\n` of a `\r\n` belongs to the same break.
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                line += 1;
                column = 0;
            }
            _ => column += c.len_utf16() as u32,
        }
    }
    Position::new(line, column)
}

/// Whether `offset` is between the `\r` and the `\n` of a break: no position
/// of the text reads as it.
fn inside_a_break(text: &str, offset: usize) -> bool {
    text[..offset].ends_with('\r') && text[offset..].starts_with('\n')
}

/// The offset of a position, by reading the text: a line past the end is the
/// text's end, a column past the end of its line is the line's end (before its
/// break), and a column inside a surrogate pair is after the character.
fn offset_by_hand(text: &str, position: Position) -> usize {
    let Some(&(start, end)) = oracles::lsp_line_ranges(text).get(position.line as usize) else {
        return text.len();
    };
    let mut units = 0;
    for (at, c) in text[start..end].char_indices() {
        if units >= position.character {
            return start + at;
        }
        units += c.len_utf16() as u32;
    }
    end
}

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    // Positions to ask for, then the text.
    let asked: Vec<(u8, u8)> = (0..u.int_in_range(0..=8)?)
        .map(|_| Ok((u.arbitrary::<u8>()?, u.arbitrary::<u8>()?)))
        .collect::<Result<_>>()?;
    let text = text(u);
    let text = &text[..text.floor_char_boundary(MAX_TEXT)];

    assert_eq!(
        utf16_len(text) as usize,
        text.encode_utf16().count(),
        "{text:?}"
    );

    let index = LineIndex::new(text);
    let boundaries = boundaries_of(text);
    let mut last = Position::default();
    for &offset in &boundaries {
        let position = offset_to_position(text, offset);
        assert_eq!(
            position,
            position_by_hand(text, offset),
            "offset {offset} of {text:?}"
        );
        assert!(
            (position.line, position.character) >= (last.line, last.character),
            "positions go forward: {text:?}"
        );
        last = position;
        // The inverse, on every character boundary but the one inside a break.
        if !inside_a_break(text, offset) {
            assert_eq!(
                position_to_offset(text, position),
                offset,
                "{position:?} of {text:?}"
            );
            assert_eq!(index.offset(position), offset, "{position:?} of {text:?}");
        }
        // The table answers as the scan does.
        assert_eq!(
            index.position(offset),
            position,
            "offset {offset} of {text:?}"
        );
    }
    // An offset inside a character counts from the character's start.
    for offset in 0..=text.len() {
        let by_hand = position_by_hand(text, offset);
        assert_eq!(
            offset_to_position(text, offset),
            by_hand,
            "offset {offset} of {text:?}"
        );
        assert_eq!(
            index.position(offset),
            by_hand,
            "offset {offset} of {text:?}"
        );
    }
    // Any position: past the end of a line, of the text, inside a pair.
    for position in positions_asked(text, &asked) {
        let offset = position_to_offset(text, position);
        assert_eq!(
            offset,
            offset_by_hand(text, position),
            "{position:?} of {text:?}"
        );
        assert!(text.is_char_boundary(offset), "{position:?} of {text:?}");
        assert_eq!(index.offset(position), offset, "{position:?} of {text:?}");
    }

    // Spans: converted in one table, none by a scan from the start, and each
    // range ends on a character in UTF-8 and UTF-16.
    let spans: Vec<ByteSpan> = boundaries
        .windows(2)
        .map(|pair| ByteSpan::new(pair[0], pair[1]))
        .chain([ByteSpan::new(0, text.len())])
        .collect();
    let before = scans_from_the_start();
    let ranges: Vec<_> = with_line_index(text, || {
        assert!(line_index_installed(text));
        spans
            .iter()
            .map(|span| span_to_range(text, *span))
            .collect()
    });
    oracles::linear_work(
        "scans of the text from its start",
        text.len(),
        (scans_from_the_start() - before) as u64,
        budgets::SCANS,
    );
    oracles::ranges_valid(text, &ranges);
    for (span, range) in spans.iter().zip(&ranges) {
        assert_eq!(*range, span_to_range(text, *span), "{span:?} of {text:?}");
        assert_eq!(*range, index.range(*span), "{span:?} of {text:?}");
    }

    lines_of(text, &asked);
    Ok(())
}

/// The offsets the run converts: 0, the start of each character after the
/// first, and the end of a text that is not empty.
fn boundaries_of(text: &str) -> Vec<usize> {
    let mut boundaries = vec![0];
    boundaries.extend(text.char_indices().skip(1).map(|(at, _)| at));
    if !text.is_empty() {
        boundaries.push(text.len());
    }
    boundaries
}

/// The positions the run asks about: each asked (line, column) with the line
/// wrapped to the text's lines and two past them, then the far corner and
/// the far end of the first line.
fn positions_asked(text: &str, asked: &[(u8, u8)]) -> Vec<Position> {
    let lines = oracles::lsp_lines(text).len() as u32;
    let mut positions: Vec<Position> = asked
        .iter()
        .map(|&(line, column)| Position::new(u32::from(line) % (lines + 2), u32::from(column)))
        .collect();
    positions.push(Position::new(u32::MAX, u32::MAX));
    positions.push(Position::new(0, u32::MAX));
    positions
}

/// The per-line conversions: UTF-16 columns and code points.
fn lines_of(text: &str, asked: &[(u8, u8)]) -> usize {
    let mut checked = 0;
    for line in oracles::lsp_lines(text) {
        for &(units, points) in asked {
            checked += 1;
            let (units, points) = (u32::from(units), usize::from(points));
            // The fewest chars that reach the column.
            let mut taken = 0;
            let mut reached = 0;
            for c in line.chars() {
                if reached >= units {
                    break;
                }
                reached += c.len_utf16() as u32;
                taken += 1;
            }
            assert_eq!(utf16_to_points(line, units), taken, "{units} in {line:?}");
            let at = line
                .char_indices()
                .nth(points)
                .map_or(line.len(), |(at, _)| at);
            assert_eq!(char_offset(line, points), at, "{points} in {line:?}");
            assert_eq!(
                utf16_prefix(line, points),
                line.chars()
                    .take(points)
                    .map(char::len_utf16)
                    .sum::<usize>(),
                "{points} in {line:?}"
            );
        }
    }
    checked
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_asked_lines_wrap_to_the_text_and_two_past_it() {
        // Two lines: asked lines wrap at four.
        let asked = [(0, 5), (1, 6), (3, 7), (4, 8), (9, 9)];
        let got: Vec<(u32, u32)> = positions_asked("a\nb", &asked)
            .iter()
            .map(|p| (p.line, p.character))
            .collect();
        assert_eq!(
            got,
            [
                (0, 5),
                (1, 6),
                (3, 7),
                (0, 8),
                (1, 9),
                (u32::MAX, u32::MAX),
                (0, u32::MAX)
            ]
        );
        // One line: wraps at three.
        let got: Vec<u32> = positions_asked("abc", &[(2, 0), (3, 0), (7, 0)])
            .iter()
            .map(|p| p.line)
            .collect();
        assert_eq!(got[..3], [2, 0, 1]);
        // Three lines.
        let got: Vec<u32> = positions_asked("\n\n", &[(4, 0), (5, 0), (6, 0)])
            .iter()
            .map(|p| p.line)
            .collect();
        assert_eq!(got[..3], [4, 0, 1]);
    }

    #[test]
    fn the_run_reads_the_text_it_is_given() {
        for text in ["", "a", "a\nb\n", "é😀\nx", "line one\r\nline two"] {
            let mut bytes = vec![3, 1, 2, 3, 4, 5, 6];
            bytes.extend_from_slice(text.as_bytes());
            let mut u = Unstructured::new(&bytes);
            assert!(run(&mut u).is_ok(), "{text:?}");
            assert_eq!(u.len(), 0, "{text:?}");
        }
    }

    #[test]
    fn the_offsets_converted_are_the_starts_of_the_characters_and_the_end() {
        assert_eq!(boundaries_of(""), [0]);
        assert_eq!(boundaries_of("a"), [0, 1]);
        assert_eq!(boundaries_of("aé😀"), [0, 1, 3, 7]);
    }

    #[test]
    fn the_per_line_conversions_are_made_for_each_line_and_each_asked_pair() {
        assert_eq!(lines_of("", &[]), 0);
        assert_eq!(lines_of("", &[(1, 2)]), 1);
        assert_eq!(lines_of("a\nb\n", &[(0, 0), (3, 4), (200, 200)]), 9);
        assert_eq!(lines_of("é😀\nx", &[(1, 1), (2, 2)]), 4);
    }
}
