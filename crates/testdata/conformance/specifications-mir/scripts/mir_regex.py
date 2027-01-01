#!/usr/bin/env python3
"""Reference reading of the regular expressions of specs/mir.md ("Regular expressions").

:func:`read` reads a pattern of a dialect into a tree, or raises :class:`NotRead`, and :func:`matches`
gives the tree's matches in a text. A tree is a tuple whose first item says what it is:

    ("set", Set)                              one character of a set
    ("row", [tree, ...])                      one behind the other
    ("either", [tree, ...])                   the first that leads to a match
    ("group", number, tree)                   a group that captures
    ("repeat", tree, least, most, how, once)  how: greedy, lazy or possessive; once: see `repeated`
    ("atomic", tree)                          its first outcome only
    ("place", name)                           a place between two characters
    ("back", number, case)                    what a group holds
    ("look", ahead, negated, tree, low, high)
    ("both", tree, tree), ("not", tree), ("number", low, high, digits)          Lucene's
"""

from __future__ import annotations

import unicodedata
from collections.abc import Callable, Iterator
from typing import Any

Tree = tuple
Span = tuple[int, int]
State = tuple[int, tuple]
"""A place in the text, and what each group holds."""

DIALECTS = ("re2", "pcre", "java", "lucene", "rust", "oniguruma", "kusto")
MOST = 1000
"""The greatest count of a repetition."""

LINE_ENDS = "\n\r\x85\u2028\u2029"
"""Java's."""
HORIZONTAL = "\t \xa0\u1680\u180e\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u202f\u205f\u3000"
VERTICAL = "\n\v\f\r\x85\u2028\u2029"
SPACES = {
    "re2": "\t\n\f\r ",
    "pcre": "\t\n\v\f\r ",
    "java": "\t\n\v\f\r ",
    "oniguruma": "\t\n\v\f\r ",
    "lucene": "\t\n\r ",
}
IGNORED = " \t\n\v\f\r"
"""What the flag `x` passes over."""
NOT_IGNORED_BY_ALL = "\x85\u200e\u200f\u2028\u2029"

Items = list[tuple[str, str]]
DIGITS: Items = [("0", "9")]
UPPER: Items = [("A", "Z")]
LOWER: Items = [("a", "z")]
WORD: Items = [*LOWER, *UPPER, *DIGITS, ("_", "_")]


def singles(text: str) -> Items:
    return [(c, c) for c in text]


POSIX: dict[str, Items] = {
    "alpha": LOWER + UPPER,
    "digit": DIGITS,
    "alnum": LOWER + UPPER + DIGITS,
    "upper": UPPER,
    "lower": LOWER,
    "space": singles("\t\n\v\f\r "),
    "blank": singles("\t "),
    "punct": [("!", "/"), (":", "@"), ("[", "`"), ("{", "~")],
    "xdigit": [*DIGITS, ("A", "F"), ("a", "f")],
    "word": WORD,
    "cntrl": [("\0", "\x1f"), ("\x7f", "\x7f")],
    "graph": [("!", "~")],
    "print": [(" ", "~")],
}
CATEGORIES = set(
    "L Lu Ll Lt Lm Lo M Mn Mc Me N Nd Nl No P Pc Pd Ps Pe Pi Pf Po S Sm Sc Sk So Z Zs Zl Zp C Cc Cf".split()
)


class NotRead(ValueError):
    """A pattern that the spec does not read."""


def rest_of(items: Items) -> Items:
    """Every character that is in none of these."""
    out, at = [], 0
    for low, high in sorted(items):
        if ord(low) > at:
            out.append((chr(at), chr(ord(low) - 1)))
        at = max(at, ord(high) + 1)
    return [*out, (chr(at), "\U0010ffff")] if at <= 0x10FFFF else out


def category(c: str, name: str) -> bool:
    return unicodedata.category(c).startswith(name)


def alphabetic(c: str) -> bool:
    """`Alphabetic`, near enough: Python has no table of it, and a mark is a word character anyway."""
    return c.isalpha() or category(c, "Nl") or "\u24b6" <= c <= "\u24e9" or "\U0001f130" <= c <= "\U0001f189"


def unicode_word(c: str) -> bool:
    return alphabetic(c) or category(c, "M") or category(c, "Nd") or category(c, "Pc")


NAMED: dict[str, Callable[[str], bool]] = {
    "digit": lambda c: category(c, "Nd"),
    "space": lambda c: c in "\t\n\v\f\r \x85\xa0\u1680\u2028\u2029\u202f\u205f\u3000" or "\u2000" <= c <= "\u200a",
    "word": lambda c: unicode_word(c) or c in "\u200c\u200d",
}


class Set:
    """A set of characters: ranges that letter case applies to, and others, all of them or none."""

    def __init__(self, folded: Items = (), plain: Items = (), named: list = (), negated: bool = False, case: str = "exact"):
        self.folded, self.plain, self.named = list(folded), list(plain), list(named)
        self.negated, self.case = negated, case

    def holds(self, c: str, alike: Callable[[str, str], tuple[str, ...]]) -> bool:
        return self.negated != (
            any(low <= x <= high for x in alike(c, self.case) for low, high in self.folded)
            or any(low <= c <= high for low, high in self.plain)
            or any(NAMED[name](c) if name in NAMED else category(c, name) for name, no in self.named if not no)
            or any(not (NAMED[name](c) if name in NAMED else category(c, name)) for name, no in self.named if no)
        )

    @property
    def never(self) -> bool:
        return not (self.negated or self.folded or self.plain or self.named)


def parts(tree: Tree) -> list[Tree]:
    return tree[1] if tree[0] in ("row", "either") else [x for x in tree[1:] if isinstance(x, tuple)]


def somewhere(tree: Tree, of: Callable[[Tree], bool]) -> bool:
    return of(tree) or any(somewhere(x, of) for x in parts(tree))


def groups_in(tree: Tree) -> int:
    return (tree[0] == "group") + sum(map(groups_in, parts(tree)))


def width(tree: Tree) -> tuple[int, int | None]:
    """The least and the most characters it can match; ``None`` when no number is the most."""
    kind = tree[0]
    if kind == "set":
        return 1, 1
    if kind in ("row", "either"):
        lows, highs = zip(*[width(x) for x in tree[1]], strict=True) if tree[1] else ((0,), (0,))
        if kind == "row":
            return sum(lows), None if None in highs else sum(highs)
        return min(lows), None if None in highs else max(highs)
    if kind in ("group", "atomic"):
        return width(tree[-1])
    if kind == "repeat":
        low, high = width(tree[1])
        return low * tree[2], 0 if high == 0 or tree[3] == 0 else None if None in (high, tree[3]) else high * tree[3]
    return (0, 0) if kind in ("place", "look") else (0, None)


# --- The five dialects that descend from Perl's -------------------------------------------------


class Reader:
    """`captures` says which groups capture: `all`, those with a `name`, or `none`."""

    def __init__(self, dialect: str, pattern: str, captures: str):
        self.d, self.i, self.captures = dialect, 0, captures
        self.t = self.unquoted(pattern)
        self.groups, self.closed, self.names = 0, set(), {}
        self.named, self.refers = set(), False
        self.tree: Tree = ("row", [])

    def unquoted(self, p: str) -> list[tuple[str, bool]]:
        r"""The characters, each with whether `\Q…\E` quotes it."""
        if self.d not in ("re2", "pcre", "java", "kusto"):
            return [(c, False) for c in p]
        out, i, quoted = [], 0, False
        while i < len(p):
            two = p[i : i + 2]
            if two == ("\\E" if quoted else "\\Q"):
                quoted, i = not quoted, i + 2
            elif quoted or two[0] != "\\" or len(two) == 1:
                out.append((p[i], quoted))
                i += 1
            elif two == "\\E":
                raise NotRead("\\E without \\Q")
            else:
                out += [(c, False) for c in two]
                i += 2
        return out

    def at(self, k: int = 0) -> str:
        """The character here, or an empty text at the end and where it is quoted."""
        j = self.i + k
        return self.t[j][0] if j < len(self.t) and not self.t[j][1] else ""

    def comes(self, text: str) -> bool:
        return all(self.at(k) == c for k, c in enumerate(text))

    def take(self, text: str) -> bool:
        if self.comes(text):
            self.i += len(text)
            return True
        return False

    def end(self) -> bool:
        return self.i >= len(self.t)

    # Groups, alternatives, repetitions

    def alternatives(self, f: dict) -> Tree:
        out = []
        while True:
            tree, f = self.row(f)
            out.append(tree)
            if not self.take("|"):
                return ("either", out) if len(out) > 1 else out[0]

    def closed_by(self, tree: Tree) -> Tree:
        if not self.take(")"):
            raise NotRead("a group that does not end")
        return tree

    def ignored(self, f: dict) -> None:
        """What the flag `x` passes over."""
        while f["x"] and not self.end():
            c = self.at()
            if c and c in NOT_IGNORED_BY_ALL:
                raise NotRead("white space that not every version passes over")
            if c == "#":
                while not self.end() and self.t[self.i][0] != "\n":
                    if self.t[self.i][0] in LINE_ENDS and self.d == "java":
                        raise NotRead("a comment that ends in Java alone")
                    self.i += 1
            elif c and c in IGNORED:
                self.i += 1
            else:
                return

    def row(self, f: dict) -> tuple[Tree, dict]:
        out: list[Tree] = []
        while True:
            self.ignored(f)
            if self.end() or self.at() in ("|", ")"):
                return ("row", out), f
            if self.comes("(?") and self.at(2) and self.at(2) in "imsxU-":
                self.i += 2
                inner = self.flags(f)
                if self.take(")"):
                    if out and self.d == "oniguruma":
                        raise NotRead("a flag behind something: Oniguruma puts the alternatives that follow in it")
                    f = inner
                    continue
                self.i += 1
                tree = self.closed_by(self.alternatives(inner))
            else:
                tree = self.item(f)
            out.append(self.repeated(tree, f))

    def flags(self, f: dict) -> dict:
        on, some, f = True, False, dict(f)
        while (c := self.at()) not in (")", ":"):
            self.i += 1
            if c == "-" and on:
                on, some = False, False
                continue
            some = True
            if c == "i":
                f["case"] = "exact" if not on else "ascii" if self.d == "java" else "simple"
            elif c == "m" and self.d == "oniguruma":
                f["s"] = on
            elif c == "m" or (c == "s" and self.d != "oniguruma"):
                f[c] = on
            elif (c == "x" and self.d not in ("re2", "kusto")) or (c == "U" and self.d in ("re2", "rust", "kusto")):
                f[c] = on
            else:
                raise NotRead(f"the flag {c!r}")
        if not some:
            raise NotRead("no flag")
        return f

    def name(self) -> str:
        out = ""
        while not self.take(">"):
            c = self.at()
            if not (c.isascii() and c.isalnum() or c == "_" and self.d != "java") or (not out and c.isdigit()):
                raise NotRead("the name of a group")
            out += c
            self.i += 1
        if not out:
            raise NotRead("the name of a group")
        return out

    def group(self, f: dict, name: str | None) -> Tree:
        if name in self.named:
            raise NotRead("two groups of one name")
        if name is not None:
            self.named.add(name)
        if self.captures == "none" or (self.captures == "name" and name is None):
            return self.closed_by(self.alternatives(f))
        self.groups += 1
        number = self.groups
        if name is not None:
            self.names[name] = number
        tree = self.closed_by(self.alternatives(f))
        self.closed.add(number)
        return ("group", number, tree)

    def look(self, f: dict, ahead: bool, negated: bool) -> Tree:
        before = self.groups
        tree = self.closed_by(self.alternatives(f))
        if (negated or not ahead or self.d == "java") and self.groups != before:
            raise NotRead("a group in a negated look, in one behind, or in any of Java's")
        if ahead:
            return ("look", True, negated, tree, 0, 0)
        low, high = width(tree)
        each = [width(x) for x in (tree[1] if tree[0] == "either" else [tree])]
        if high is None or (self.d != "java" and any(a != b for a, b in each)):
            raise NotRead("a look behind of no fixed length")
        return ("look", False, negated, tree, low, high)

    def parenthesis(self, f: dict) -> Tree:
        perl = self.d in ("pcre", "java", "oniguruma")
        if self.take("(?:"):
            return self.closed_by(self.alternatives(f))
        for start, ahead, negated in (("(?=", True, False), ("(?!", True, True), ("(?<=", False, False), ("(?<!", False, True)):
            if perl and self.take(start):
                return self.look(f, ahead, negated)
        if perl and self.take("(?>"):
            before = self.groups
            tree = self.closed_by(self.alternatives(f))
            if self.d == "java" and self.groups != before:
                raise NotRead("a group in an atomic one, which Java leaves set where it fails")
            return ("atomic", tree)
        if self.take("(?<") or (self.d in ("re2", "pcre", "rust", "kusto") and self.take("(?P<")):
            return self.group(f, self.name())
        if self.comes("(?") or self.comes("(*"):
            raise NotRead("a kind of group")
        self.i += 1
        return self.group(f, None)

    def counts(self) -> tuple[int, int | None, int] | None:
        """The counts of `{2}`, `{2,}` or `{2,3}` here, and its length."""
        text = "".join(c if not quoted else "\\" for c, quoted in self.t[self.i : self.i + 32])
        inside, end, _ = text[1:].partition("}")
        low, comma, high = inside.partition(",")
        digits = lambda s: s.isascii() and s.isdigit()  # noqa: E731
        if not text.startswith("{") or not end or not digits(low) or not (digits(high) or high == ""):
            return None
        return int(low), int(high) if high else None if comma else int(low), len(inside) + 2

    def repeated(self, tree: Tree, f: dict) -> Tree:
        self.ignored(f)
        counted = self.at() == "{"
        if self.at() and self.at() in "*+?":
            low, high, length = {"*": (0, None, 1), "+": (1, None, 1), "?": (0, 1, 1)}[self.at()]
        elif (found := self.counts()) is not None:
            low, high, length = found
        else:
            return tree
        self.i += length
        if low > MOST or (high is not None and (high > MOST or high < low)):
            raise NotRead("the counts of a repetition")
        how = "lazy" if f["U"] else "greedy"
        if self.at() and self.at() in "?+" and counted and self.d == "oniguruma":
            raise NotRead("a count and a second sign, which Oniguruma reads as two repetitions")
        if self.take("?"):
            how = "greedy" if f["U"] else "lazy"
        elif self.d in ("pcre", "java", "oniguruma") and self.take("+"):
            how = "possessive"
        self.ignored(f)
        if self.at() and (self.at() in "*+?" or (self.comes("{") and self.at(1) and self.at(1) in "0123456789, ")):
            raise NotRead("a repetition of a repetition")
        self.allowed(tree, low, high, how)
        return ("repeat", tree, low, high, how, self.d in ("re2", "rust", "kusto"))

    def allowed(self, tree: Tree, low: int, high: int | None, how: str) -> None:
        """Whether the engines agree with this text on the repetition."""
        if tree[0] in ("place", "look"):
            raise NotRead("a repetition of a place")
        held, (least, most) = groups_in(tree), width(tree)
        if held and high == 0:
            raise NotRead("a group that is never repeated")
        if self.d == "java" and how == "possessive" and (held or low > 1):
            raise NotRead("a possessive repetition of a group, or of two or more")
        if self.d == "java" and high != 1 and (held > 1 or somewhere(tree, lambda x: x[0] == "repeat" and groups_in(x) > 0)):
            raise NotRead("a repetition of several groups, or of a repeated one, which Java leaves set where it fails")
        if least > 0 or high in (0, 1):
            return
        if high is not None or low > 1:
            raise NotRead("a count of what can be empty")
        if self.d in ("re2", "rust", "kusto") and somewhere(tree, lambda x: x[0] == "repeat" and x[4] == "lazy"):
            raise NotRead("a lazy repetition in a repetition of what can be empty")
        if held and (self.d == "oniguruma" or (self.d == "java" and most == 0)):
            raise NotRead("a group in a repetition of what can be empty")

    # One item

    def one(self, c: str, f: dict) -> Tree:
        return ("set", Set(singles(c), case=f["case"]))

    def item(self, f: dict) -> Tree:
        c, d = self.at(), self.d
        if c == "(":
            return self.parenthesis(f)
        self.i += 1
        if not c:
            return self.one(self.t[self.i - 1][0], f)
        if c == "[":
            return ("set", self.bracket(f))
        if c == "\\":
            return self.escape(f)
        if c == ".":
            return ("set", Set(plain=singles("" if f["s"] else LINE_ENDS if d == "java" else "\n"), negated=True))
        if c == "^":
            return ("place", PLACES[d][2 if f["m"] else 0])
        if c == "$":
            return ("place", PLACES[d][3 if f["m"] else 1])
        if c in "*+?":
            raise NotRead("a repetition of nothing")
        if c == "{" and (d in ("java", "rust") or (self.at() and self.at() in "0123456789, ")):
            raise NotRead("a brace that is no repetition")
        return self.one(c, f)

    def escape(self, f: dict) -> Tree:
        c, d = self.at(), self.d
        if (found := self.class_escape(f)) is not None:
            return ("set", found)
        perl = d in ("pcre", "java", "oniguruma")
        if c and (c in "Az" or c in "bB" or (c == "Z" and perl)):
            self.i += 1
            if c in "bB" and self.at() == "{" or c == "B" and d == "re2":
                raise NotRead("a boundary of another kind, or RE2's \\B, which is also inside a character")
            word = {"java": "java_word", "rust": "unicode_word", "oniguruma": "mark_word"}.get(d, "word")
            return ("place", {"A": "start", "z": "end", "Z": PLACES[d][4], "b": f"{word}_edge", "B": f"no_{word}_edge"}[c])
        if perl and c and c in "123456789":
            self.i += 1
            number, self.refers = int(c), True
            if "0" <= self.at() <= "9" or number not in self.closed or (self.names and d == "oniguruma"):
                raise NotRead("a reference to a group")
            return ("back", number, f["case"])
        if perl and self.take("k<"):
            self.refers = True
            number = self.names.get(self.name())
            if number not in self.closed:
                raise NotRead("a reference to a group")
            return ("back", number, f["case"])
        return self.one(self.character(False), f)

    def character(self, inside: bool) -> str:
        """The character that an escape stands for, behind its backslash."""
        c, d = self.at(), self.d
        letters = {"a": "\a", "f": "\f", "n": "\n", "r": "\r", "t": "\t"}
        if d in ("re2", "rust", "oniguruma", "kusto"):
            letters["v"] = "\v"
        if d in ("pcre", "java", "oniguruma"):
            letters["e"] = "\x1b"
        if inside and d in ("pcre", "oniguruma"):
            letters["b"] = "\b"
        self.i += 1
        if c in letters:
            return letters[c]
        if c == "x" and d != "oniguruma" and self.take("{"):
            digits = ""
            while not self.take("}"):
                digits += self.hexadecimal(1)
            if not 1 <= len(digits) <= 8:
                raise NotRead("a character's number")
            return self.numbered(int(digits, 16))
        if c == "x" or (c == "u" and d in ("java", "rust", "oniguruma")):
            number = int(self.hexadecimal(2 if c == "x" else 4), 16)
            if d == "oniguruma" and number > 0x7F:
                raise NotRead("a byte, or a character that Oniguruma repeats byte by byte")
            return self.numbered(number)
        if " " <= c <= "~" and not c.isalnum() and c not in "<>":
            return c
        raise NotRead(f"the escape \\{c}")

    def hexadecimal(self, many: int) -> str:
        out = "".join(self.at(k) for k in range(many))
        if len(out) != many or not all(c in "0123456789abcdefABCDEF" for c in out):
            raise NotRead("a character's number")
        self.i += many
        return out

    def numbered(self, number: int) -> str:
        if number > 0x10FFFF or 0xD800 <= number < 0xE000:
            raise NotRead("a character's number")
        return chr(number)

    def class_escape(self, f: dict) -> Set | None:
        """`\\d` and its like, behind the backslash."""
        c, d = self.at(), self.d
        low, no = c.lower(), c.isupper()
        if not c or low not in "dwshvp" or (low in "hv" and d not in ("pcre", "java")):
            return None
        self.i += 1
        if low == "p":
            name = self.at()
            self.i += 1
            if name == "{":
                name = ""
                while not self.take("}"):
                    if not self.at():
                        raise NotRead("a property")
                    name += self.at()
                    self.i += 1
            elif d == "oniguruma":
                raise NotRead("a property")
            if name not in CATEGORIES or f["case"] != "exact":
                raise NotRead("a property, or one without regard to letter case")
            return Set(named=[(name, no)])
        if d in ("rust", "kusto"):
            return Set(named=[({"d": "digit", "w": "word", "s": "space"}[low], no)])
        items = {"d": DIGITS, "w": WORD, "s": singles(SPACES[d]), "h": singles(HORIZONTAL), "v": singles(VERTICAL)}[low]
        if low == "w" and d == "re2" and f["case"] == "simple":
            items = items + singles("\u017f\u212a")
        return Set(plain=rest_of(items) if no else items)

    # A class in brackets

    def posix(self, f: dict) -> Set | None:
        """`[:alpha:]` and its like, where one comes."""
        if not self.comes("[") or self.d not in ("re2", "pcre", "kusto"):
            if self.comes("[") and not (self.d == "rust" and self.comes("[:")):
                raise NotRead("a class in a class")
            if not self.comes("["):
                return None
        if self.at(1) and self.at(1) in ".=":
            raise NotRead("a collating element")
        if self.at(1) != ":":
            return None
        k = 2
        while self.at(k) and (self.at(k).isalpha() or self.at(k) == "^"):
            k += 1
        name = "".join(self.at(x) for x in range(2, k))
        no, name = name.startswith("^"), name.removeprefix("^")
        if self.at(k) != ":" or self.at(k + 1) != "]" or name not in POSIX or (no and (f["case"] != "exact" or self.d in ("pcre", "kusto"))):
            raise NotRead("a POSIX class")
        self.i += k + 2
        if self.d == "pcre" and f["case"] != "exact" and name in ("upper", "lower"):
            name = "alpha"
        items = rest_of(POSIX[name]) if no else POSIX[name]
        return Set(plain=items) if self.d == "pcre" else Set(folded=items)

    def member(self, f: dict) -> str | Set:
        """A character of a class, or a class."""
        d = self.d
        if (found := self.posix(f)) is not None:
            return found
        if self.take("\\"):
            found = self.class_escape(f)
            return self.character(True) if found is None else found
        if self.end():
            raise NotRead("a class that does not end")
        c = self.at()
        if not c and self.d in ("re2", "kusto"):
            raise NotRead("a quoted character in a class")
        if c and c in "&~" and self.at(1) == c and d not in ("re2", "pcre"):
            raise NotRead("an operator between classes")
        if c and f["x"] and (c in NOT_IGNORED_BY_ALL or (d in ("java", "rust") and (c in IGNORED or c == "#"))):
            raise NotRead("white space in a class under the flag x")
        self.i += 1
        return self.t[self.i - 1][0]

    def bracket(self, f: dict) -> Set:
        d, out = self.d, Set(case=f["case"])
        out.negated = self.take("^")
        first, posix, upper = True, False, False
        if d in ("java", "oniguruma", "kusto") and self.at() == "]":
            raise NotRead("a class that starts with ]")
        while first or not self.take("]"):
            if self.at() == "-" and ((not first and self.at(1) != "]") or self.at(1) == "-"):
                raise NotRead("a hyphen between members")
            posix = posix or self.comes("[:")
            upper = upper or (self.at() == "\\" and self.at(1) != "" and self.at(1) in "DWSHV")
            low = self.member(f)
            first = False
            ranges = self.at() == "-" and self.at(1) != "]"
            if isinstance(low, Set):
                if ranges:
                    raise NotRead("a hyphen behind a class")
                out.folded += low.folded
                out.plain += low.plain
                out.named += low.named
                continue
            high = low
            if ranges:
                self.i += 1
                if self.at() and self.at() in "[-":
                    raise NotRead("the end of a range")
                high = self.member(f)
                if isinstance(high, Set) or high < low:
                    raise NotRead("the end of a range")
            out.folded.append((low, high))
        if d == "pcre" and posix and upper:
            raise NotRead("a POSIX class beside a negated escape, which PCRE2 misreads")
        if d == "oniguruma" and out.case != "exact" and any(high > "\x7f" for _, high in out.folded):
            raise NotRead("a class beyond ASCII without regard to letter case")
        return out


PLACES = {
    # `^`, `$`, both under the flag `m`, and `\Z`.
    "re2": ("start", "end", "after_newline", "before_newline", ""),
    "rust": ("start", "end", "after_newline", "before_newline", ""),
    "kusto": ("start", "end", "after_newline", "before_newline", ""),
    "pcre": ("start", "last_newline", "line_start", "before_newline", "last_newline"),
    "java": ("start", "last_line_end", "java_line_start", "java_line_end", "last_line_end"),
    "oniguruma": ("line_start", "ruby_line_end", "line_start", "ruby_line_end", "last_newline"),
}


# --- Lucene's -----------------------------------------------------------------------------------


class LuceneReader:
    def __init__(self, pattern: str, case: str):
        self.p, self.i, self.case = pattern, 0, case

    def at(self) -> str:
        return self.p[self.i : self.i + 1]

    def take(self, c: str) -> bool:
        if self.at() == c:
            self.i += 1
            return True
        return False

    def union(self) -> Tree:
        out = [self.intersection()]
        while self.take("|"):
            out.append(self.intersection())
        return ("either", out) if len(out) > 1 else out[0]

    def intersection(self) -> Tree:
        tree = self.row()
        return ("both", tree, self.intersection()) if self.take("&") else tree

    def row(self) -> Tree:
        out = [self.repeated()]
        while self.at() and self.at() not in ")|&":
            out.append(self.repeated())
        return ("row", out)

    def number(self) -> int:
        start = self.i
        while "0" <= self.at() <= "9":
            self.i += 1
        if not 1 <= self.i - start <= 9:
            raise NotRead("a number")
        return int(self.p[start : self.i])

    def repeated(self) -> Tree:
        tree = self.complement()
        while self.at() and self.at() in "?*+{":
            sign = self.at()
            self.i += 1
            low, high = {"?": (0, 1), "*": (0, None), "+": (1, None), "{": (0, None)}[sign]
            if sign == "{":
                low = high = self.number()
                if self.take(","):
                    high = self.number() if "0" <= self.at() <= "9" else None
                if not self.take("}") or low > MOST or (high is not None and (high > MOST or high < low)):
                    raise NotRead("the counts of a repetition")
            if somewhere(tree, lambda x: x[0] in ("both", "not") or (x[0] == "set" and x[1].never)):
                raise NotRead("a repetition of what may match nothing, not even an empty text")
            tree = ("repeat", tree, low, high, "greedy", False)
        return tree

    def complement(self) -> Tree:
        return ("not", self.complement()) if self.take("~") else self.simple()

    def class_escape(self) -> Items | None:
        c = self.p[self.i + 1 : self.i + 2]
        if self.at() != "\\" or not c or c not in "dDwWsS":
            return None
        self.i += 2
        items = {"d": DIGITS, "w": WORD, "s": singles(SPACES["lucene"])}[c.lower()]
        return rest_of(items) if c.isupper() else items

    def character(self) -> str:
        if self.take("\\") and self.at().isascii() and self.at().isalnum():
            raise NotRead(f"the escape \\{self.at()}")
        if not self.at():
            raise NotRead("the end of the pattern")
        self.i += 1
        return self.p[self.i - 1]

    def bracket(self) -> Set:
        out = Set(case=self.case)
        out.negated = self.take("^")
        while True:
            negated_escape = self.p[self.i : self.i + 2] in ("\\D", "\\W", "\\S")
            if (items := self.class_escape()) is not None:
                if out.negated and negated_escape:
                    raise NotRead("a negated escape in a negated class")
                out.plain += items
            else:
                escaped = self.at() == "\\"
                low = self.character()
                # An escaped backslash starts no range, in Lucene 9 and 10.
                if low != "\\" and self.take("-"):
                    if escaped:
                        raise NotRead("an escaped character before a - in a class")
                    high = self.character()
                    if high < low or low == "\0":
                        raise NotRead("a range")
                    # Its own flag for letter case leaves a range as it is written.
                    (out.plain if self.case == "ascii" else out.folded).append((low, high))
                else:
                    out.folded.append((low, low))
            if not self.at():
                raise NotRead("a class that does not end")
            if self.take("]"):
                return out

    def simple(self) -> Tree:
        anything = ("set", Set(negated=True))
        if (items := self.class_escape()) is not None:
            return ("set", Set(plain=items))
        if self.take("["):
            return ("set", self.bracket())
        if self.take("."):
            return anything
        if self.take("#"):
            return ("set", Set())
        if self.take("@"):
            return ("repeat", anything, 0, None, "greedy", False)
        if self.take('"'):
            text, end, _ = self.p[self.i :].partition('"')
            if not end:
                raise NotRead("a quote that does not end")
            self.i += len(text) + 1
            return ("row", [("set", Set(singles(c), case=self.case)) for c in text])
        if self.take("("):
            if self.take(")"):
                return ("row", [])
            tree = self.union()
            if not self.take(")"):
                raise NotRead("a group that does not end")
            return tree
        if self.take("<"):
            start = self.i
            low = self.number()
            first = self.i - start
            if not self.take("-"):
                raise NotRead("an automaton by name")
            high = self.number()
            second = self.i - start - first - 1
            if not self.take(">"):
                raise NotRead("an automaton by name")
            return ("number", min(low, high), max(low, high), first if first == second else 0)
        return ("set", Set(singles(self.character()), case=self.case))


def read(
    dialect: str, pattern: str, flags: str = "", case: str = "exact", seen: bool = True, every: bool = True
) -> tuple[Tree, int, dict[str, int]]:
    """A pattern's tree, how many groups it has, and the numbers of those with a name.

    `seen` says whether anything reads what a group holds, and `every` whether more than the first match counts.
    """
    if case == "full":
        raise NotRead("full case folding, which has no meaning for a pattern")
    if dialect == "lucene":
        lucene = LuceneReader(pattern, case)
        tree = lucene.union() if pattern else ("row", [])
        if lucene.i < len(pattern) or set(flags) - {"s"}:
            raise NotRead("a flag, or a parenthesis that closes nothing")
        return tree, 0, {}
    if set(flags) - set("sm" if dialect in ("re2", "kusto") else "smx") or (dialect == "oniguruma" and every):
        raise NotRead("a flag, or every match of Oniguruma")
    given = {"case": case, "U": False, **{letter: letter in flags for letter in "smx"}}

    def reading(captures: str) -> Reader | None:
        """`None` where a reference to a group stops it, and not every group captures."""
        reader = Reader(dialect, pattern, captures)
        try:
            reader.tree = reader.alternatives(given)
        except NotRead:
            if captures != "all" and reader.refers:
                return None
            raise
        if not reader.end():
            raise NotRead("a parenthesis that closes nothing")
        return reader

    reader = None if seen else reading("none")
    if reader is None and dialect == "oniguruma":
        # There a group without a name captures only where none has a name. The reading with the named
        # ones alone comes first, so that no rule about groups refuses for one that does not capture.
        reader = reading("name")
        if reader is not None and not reader.names:
            reader = None
    if reader is None:
        reader = reading("all")
        if dialect == "oniguruma" and reader.names:
            # Only a reference by number stops the reading above and not this one.
            raise NotRead("a reference by number where a group has a name")
    if dialect == "kusto" and every and width(reader.tree)[0] == 0:
        raise NotRead("every match of what can be empty, which Kusto looks for inside a character")
    return reader.tree, reader.groups, reader.names


# --- Matching -----------------------------------------------------------------------------------


class Matcher:
    def __init__(self, text: str, alike: Callable[[str, str], tuple[str, ...]]):
        self.s, self.alike = text, alike

    def outcomes(self, tree: Tree, state: State) -> Iterator[State]:
        """Where a tree can lead from a state, the preferred first."""
        kind, (at, groups), s = tree[0], state, self.s
        if kind == "set":
            if at < len(s) and tree[1].holds(s[at], self.alike):
                yield at + 1, groups
        elif kind == "row":
            yield from self.row(tree[1], state)
        elif kind == "either":
            for x in tree[1]:
                yield from self.outcomes(x, state)
        elif kind == "group":
            for to, held in self.outcomes(tree[2], state):
                yield to, (*held[: tree[1]], (at, to), *held[tree[1] + 1 :])
        elif kind == "repeat":
            _, body, low, high, how, once = tree
            found = self.repeated(body, low, high, how == "lazy", once, False, state)
            yield from [x for x in [next(found, None)] if x] if how == "possessive" else found
        elif kind == "atomic":
            yield from [x for x in [next(self.outcomes(tree[1], state), None)] if x]
        elif kind == "place":
            if self.place(tree[1], at):
                yield state
        elif kind == "back":
            if groups[tree[1]] is not None:
                start, end = groups[tree[1]]
                to = at + end - start
                if to <= len(s) and all(s[at + k] in self.alike(s[start + k], tree[2]) for k in range(end - start)):
                    yield to, groups
        elif kind == "look":
            _, ahead, negated, body, low, high = tree
            if ahead:
                found = next(self.outcomes(body, state), None)
                if (found is None) == negated:
                    yield at, groups if negated else found[1]
            elif negated != any(
                to == at for start in range(max(0, at - high), at - low + 1) for to, _ in self.outcomes(body, (start, groups))
            ):
                yield state
        elif kind == "both":
            ends = {to for to, _ in self.outcomes(tree[2], state)}
            yield from (x for x in self.outcomes(tree[1], state) if x[0] in ends)
        elif kind == "not":
            ends = {to for to, _ in self.outcomes(tree[1], state)}
            yield from ((to, groups) for to in range(at, len(s) + 1) if to not in ends)
        elif kind == "number":
            _, low, high, digits = tree
            to = at
            while to < len(s) and "0" <= s[to] <= "9":
                to += 1
                if low <= int(s[at:to]) <= high and digits in (0, to - at):
                    yield to, groups

    def row(self, trees: list[Tree], state: State) -> Iterator[State]:
        if not trees:
            yield state
            return
        for between in self.outcomes(trees[0], state):
            yield from self.row(trees[1:], between)

    def repeated(self, tree: Tree, low: int, high: int | None, lazy: bool, once: bool, later: bool, state: State) -> Iterator[State]:
        """A repetition. A pass that is empty is the last; with `once` it counts only as the first."""
        if high == 0:
            yield state
            return
        if low == 0 and lazy:
            yield state
        for between in self.outcomes(tree, state):
            if between[0] > state[0]:
                yield from self.repeated(tree, max(low - 1, 0), None if high is None else high - 1, lazy, once, True, between)
            elif not (once and later):
                yield between
        if low == 0 and not lazy:
            yield state

    def place(self, name: str, at: int) -> bool:
        s, n = self.s, len(self.s)
        before, after = s[at - 1 : at] if at else "", s[at : at + 1]
        in_break = before == "\r" and after == "\n"
        if name.endswith("_edge"):
            kind = name.removeprefix("no_").removesuffix("_edge")
            return (self.in_word(kind, at - 1) != self.in_word(kind, at)) != name.startswith("no_")
        return {
            "start": at == 0,
            "end": at == n,
            "after_newline": at == 0 or before == "\n",
            "before_newline": at == n or after == "\n",
            "line_start": at == 0 or (before == "\n" and at < n),
            "last_newline": at == n or (at == n - 1 and after == "\n"),
            "ruby_line_end": after == "\n" or (at == n and before != "\n"),
            "java_line_start": at < n and (at == 0 or (before in LINE_ENDS and not in_break)),
            "java_line_end": at == n or (after in LINE_ENDS and not in_break),
            "last_line_end": at == n or (not in_break and (s[at:] == "\r\n" or (at == n - 1 and after in LINE_ENDS))),
        }[name]

    def in_word(self, kind: str, at: int) -> bool:
        if not 0 <= at < len(self.s):
            return False
        c = self.s[at]
        if kind in ("unicode_word", "mark_word"):
            return NAMED["word"](c) if kind == "unicode_word" else unicode_word(c)
        if (c.isascii() and c.isalnum()) or c == "_":
            return True
        if kind == "word" or not category(c, "Mn"):
            return False
        while at >= 0 and category(self.s[at], "Mn"):
            at -= 1
        return at >= 0 and (category(self.s[at], "L") or category(self.s[at], "Nd"))


def matches(
    dialect: str, tree: Tree, groups: int, text: str, alike: Callable[[str, str], tuple[str, ...]], whole: bool = False
) -> Iterator[tuple[Span | None, ...]]:
    """The successive matches in a text: where each stands, and what each of its groups holds."""
    matcher, none, n = Matcher(text, alike), (None,) * (groups + 1), len(text)
    if whole:
        for to, held in matcher.outcomes(tree, (0, none)):
            if to == n:
                yield ((0, n), *held[1:])
                return
        return
    at, last = 0, -1
    while at <= n:
        found = next(((at, *x) for x in matcher.outcomes(tree, (at, none))), None)
        if found is None or (found[1] == at == last and dialect in ("re2", "rust", "kusto")):
            at += 1
            continue
        yield ((at, found[1]), *found[2][1:])
        last = found[1]
        if last > at:
            at = last
            continue
        # Behind an empty match PCRE2 looks for one that is not, at the same place.
        longer = next((x for x in matcher.outcomes(tree, (at, none)) if x[0] > at), None) if dialect == "pcre" else None
        if longer is None:
            at += 1
            continue
        yield ((at, longer[0]), *longer[1][1:])
        at = last = longer[0]


def value(found: tuple[Span | None, ...], number: int, text: str) -> Any:
    """What a group of a match holds, or ``None``."""
    span = found[number] if number < len(found) else None
    return None if span is None else text[span[0] : span[1]]
