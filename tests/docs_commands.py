"""Extract and resolve the ``opentide`` invocations printed in ``docs/``.

The tutorial e2e suite copies **YAML** fences out of the docs and validates
them, which is why it caught quoted dates (#178). It never ran the **command**
fences, so every page could keep printing flags and subcommands the CLI had
stopped accepting: ``--path`` where the CLI wanted a positional, ``--json``
after the subcommand instead of before it, ``opentide explorer build`` which
was never registered at all (#247, #270).

Resolution reads the command tree the command line describes itself
(``opentide --json commands``, read once) and parses as it does: options bind to
the command whose token span they appear in. The boolean root flags
(``--json``, ``--no-color``, ``--debug``, ``--quiet``) are the exception: the
command line hoists them from anywhere before ``--``, so
``opentide validate --json`` resolves like ``opentide --json validate``.

Output samples had the same gap: a ``text`` block under a command was never
compared with what the command prints, so the deploy dry-run sample went on
showing lines 0.5.0 never emits (#299). A sample opts in by naming its
command, ``output-of="opentide …"``, in the fence's info string; one that reads
like CLI output and does not opt in has to say it is ``illustrative``.
"""

from __future__ import annotations

import json
import re
import shlex
import subprocess
import sys
from collections.abc import Iterator
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Any

#: The phases a bare ``opentide generate`` takes as words (``generate schemas templates``).
GENERATE_PHASES = frozenset({"schemas", "templates", "vocabs", "snippets"})
#: The shells ``--show-completion`` and ``--install-completion`` read after them.
SHELLS = frozenset({"bash", "zsh", "fish", "powershell", "pwsh"})


@cache
def catalogue() -> dict[str, Any]:
    """``opentide --json commands``: the command tree, its options and arguments."""
    done = subprocess.run(
        [sys.executable, "-m", "opentide", "--json", "commands"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
        timeout=120,
    )
    return json.loads(done.stdout)


@cache
def _hidden_command(path: str) -> bool:
    """Whether *path* is a command the catalogue leaves out: its ``--help`` exits 0."""
    done = subprocess.run(
        [sys.executable, "-m", "opentide", *path.split(" "), "--help"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
        timeout=120,
    )
    return done.returncode == 0


def hoisted_flags() -> frozenset[str]:
    """The root's boolean flags, which the command line reads anywhere before ``--``."""
    return frozenset(
        flag
        for option in catalogue()["global_options"]
        if option["is_flag"]
        for flag in option["flags"]
        if flag not in ("--version", "-V")
    )


ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"

#: Fence languages that hold shell transcripts rather than output samples.
SHELL_LANGUAGES = frozenset({"bash", "sh", "shell", "console"})
#: Fence languages that hold what a command prints.
OUTPUT_LANGUAGES = frozenset({"text", "json"})

#: Tokens that end the invocation being parsed; whatever follows is a separate
#: command or a redirect target, neither of which the CLI has to recognise.
TERMINATORS = frozenset({"|", "||", "&&", ";", ">", ">>", "<", "&"})

#: CommonMark fence: three or more backticks or tildes, then an info string
#: whose first word is the language (Fumadocs adds ``title="…"`` after it).
_FENCE = re.compile(r"^(?P<marker>`{3,}|~{3,})\s*(?P<info>.*)$")
#: A file-descriptor number glued to a redirect (``2>/dev/null``, ``2>&1``).
_FD_REDIRECT = re.compile(r"(^|\s)\d+(?=[<>])")
#: Characters shlex treats as operators when ``punctuation_chars`` is on.
_OPERATOR_CHARS = frozenset("();<>|&")
#: ``<uuid>``-style placeholders, which an operator-aware lexer would otherwise
#: read as an input redirect and an output redirect.
_PLACEHOLDER = re.compile(r"<([^\s<>]+)>")
_OPEN, _CLOSE = "\x00", "\x01"
_ENV_ASSIGNMENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*=")
#: Shell keywords that may precede a command inside a documented snippet.
KEYWORDS = frozenset({"if", "then", "else", "elif", "fi", "while", "until", "do", "done", "!"})


@dataclass(frozen=True)
class DocCommand:
    """One ``opentide …`` invocation as printed in a documentation page."""

    page: str
    line: int
    source: str
    argv: tuple[str, ...]

    def __str__(self) -> str:
        return f"{self.page}:{self.line}: {self.source}"


@dataclass(frozen=True)
class CodeFence:
    """One fenced block: its info string, the line it opens on, and its body."""

    info: str
    line: int
    body: tuple[str, ...]

    @property
    def language(self) -> str:
        return self.info.split()[0].lower() if self.info else ""


def iter_fences(text: str) -> Iterator[CodeFence]:
    """Yield every fenced block in *text*, in document order.

    Follows CommonMark closely enough for documentation: a fence closes only on
    the same character repeated at least as many times with no info string, so
    a ```` ```bash title="x" ```` opener or a four-backtick block that quotes a
    three-backtick one cannot flip the in/out state for the rest of the page.
    """
    marker: str | None = None
    info = ""
    opened = 0
    body: list[str] = []
    for number, raw in enumerate(text.splitlines(), start=1):
        fence = _FENCE.match(raw.strip())
        if marker is None:
            if fence is not None:
                marker, info, opened, body = fence["marker"], fence["info"].strip(), number, []
            continue
        if (
            fence is not None
            and fence.group("marker")[0] == marker[0]
            and len(fence.group("marker")) >= len(marker)
            and not fence.group("info").strip()
        ):
            yield CodeFence(info, opened, tuple(body))
            marker = None
            continue
        body.append(raw)
    if marker is not None:
        yield CodeFence(info, opened, tuple(body))


def _iter_fenced(text: str) -> Iterator[tuple[str, int, str]]:
    """Yield ``(language, line_number, raw_line)`` for every line inside a fence."""
    for fence in iter_fences(text):
        for offset, raw in enumerate(fence.body, start=1):
            yield fence.language, fence.line + offset, raw


def iter_shell_lines(text: str) -> Iterator[tuple[int, str]]:
    """Yield ``(line_number, command)`` for each line inside a shell fence.

    Backslash continuations are joined so a wrapped invocation is parsed as the
    single command the reader would paste.
    """
    pending: list[str] = []
    pending_line = 0
    previous = -1
    for language, number, raw in _iter_fenced(text):
        if number != previous + 1:
            # A new fence started; a continuation cannot cross it.
            pending = []
        previous = number
        if language not in SHELL_LANGUAGES:
            continue
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if pending:
            pending.append(line)
        else:
            pending_line = number
            pending = [line]
        if line.endswith("\\"):
            continue
        joined = " ".join(part.rstrip("\\").strip() for part in pending)
        pending = []
        yield pending_line, joined


def split_invocations(line: str) -> Iterator[list[str]]:
    """Split a shell line into the argv lists it runs, dropping redirects.

    Operators are recognised without surrounding spaces (``a|b``, ``a;b``,
    ``$(opentide info)``), and a redirect's file descriptor and target are
    dropped rather than read as positional arguments (``2>/dev/null``).
    """
    shielded = _PLACEHOLDER.sub(rf"{_OPEN}\1{_CLOSE}", _FD_REDIRECT.sub(r"\1", line))
    lexer = shlex.shlex(shielded, posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    try:
        tokens = [token.replace(_OPEN, "<").replace(_CLOSE, ">") for token in lexer]
    except ValueError:
        # Unbalanced quotes: a prose snippet, not something a reader pastes.
        return
    current: list[str] = []
    skip_target = False
    for token in tokens:
        if skip_target:
            skip_target = False
            continue
        if token and set(token) <= _OPERATOR_CHARS:
            if "<" in token or ">" in token:
                skip_target = True
            if current:
                yield current
            current = []
            continue
        current.append(token)
    if current:
        yield current


#: ``uv run`` / ``uvx`` / ``pipx run`` options that consume the next token.
_LAUNCHER_VALUE_OPTIONS = frozenset(
    {"--from", "--with", "--python", "-p", "--spec", "--project", "--directory", "--package"}
)
_LAUNCHERS: tuple[tuple[str, ...], ...] = (("uv", "run"), ("uvx",), ("pipx", "run"))


def _strip_launcher(tokens: list[str]) -> list[str] | None:
    """Drop a ``uv run`` / ``uvx`` / ``pipx run`` prefix and its own options.

    Returns ``None`` when the launcher runs some other program, and the tokens
    unchanged when there is no launcher.
    """
    for launcher in _LAUNCHERS:
        if tuple(tokens[: len(launcher)]) != launcher:
            continue
        rest = tokens[len(launcher) :]
        index = 0
        while index < len(rest):
            token = rest[index]
            if not token.startswith("-"):
                return rest[index:]
            index += 2 if token in _LAUNCHER_VALUE_OPTIONS else 1
        return None
    return tokens


def normalise(argv: list[str]) -> tuple[str, ...] | None:
    """Return the ``opentide`` argv in *argv*, or ``None`` when there is none."""
    tokens = list(argv)
    while tokens and (
        tokens[0] == "$" or tokens[0] in KEYWORDS or _ENV_ASSIGNMENT.match(tokens[0])
    ):
        tokens.pop(0)
    launched = _strip_launcher(tokens)
    if not launched or Path(launched[0]).name != "opentide":
        return None
    return tuple(launched[1:])


def documented_commands(
    paths: list[Path] | None = None, *, refused: bool = False
) -> list[DocCommand]:
    """Every ``opentide`` invocation printed in the documentation tree.

    One in a fence marked ``exit=2`` shows a mistake the command line refuses:
    those are left out, and *refused* gives only them.
    """
    pages = sorted(paths if paths is not None else DOCS.rglob("*.md"))
    found: list[DocCommand] = []
    for page in pages:
        relative = page.relative_to(ROOT).as_posix()
        text = page.read_text(encoding="utf-8")
        mistakes = {
            fence.line + offset
            for fence in iter_fences(text)
            if (code := _EXIT.search(fence.info)) and code["code"] == "2"
            for offset in range(1, len(fence.body) + 1)
        }
        for number, line in iter_shell_lines(text):
            if (number in mistakes) != refused:
                continue
            for argv in split_invocations(line):
                tokens = normalise(argv)
                if tokens is None:
                    continue
                found.append(DocCommand(relative, number, line, tokens))
    return found


#: ``output-of="opentide …"`` on a ``text`` / ``json`` fence names the command
#: whose output it shows, ``exit=N`` the code that command returns (``0`` when
#: absent; ``exit=2`` on a ``bash`` fence marks a command shown as a mistake),
#: and ``state=NAME`` an edit the harness makes to the repository
#: first. Fumadocs reads only ``title``, ``tab``, ``noCopy`` and
#: ``lineNumbers`` from fence meta, and GitHub only the language, so none of
#: them renders.
_OUTPUT_OF = re.compile(r'(?:^|\s)output-of="(?P<command>[^"]*)"')
_EXIT = re.compile(r"(?:^|\s)exit=(?P<code>\d+)(?=\s|$)")
_STATE = re.compile(r"(?:^|\s)state=(?P<name>[\w-]+)(?=\s|$)")
_HEADING = re.compile(r"^#{1,6}\s")
_STATED_EXIT = re.compile(r"\bexit(?:s| code)?\s+`(?P<code>\d+)`")


@dataclass(frozen=True)
class DocOutput:
    """An output sample paired with the ``opentide`` command that prints it."""

    page: str
    line: int
    language: str
    command: str
    #: ``None`` when ``command`` is not exactly one ``opentide`` invocation.
    argv: tuple[str, ...] | None
    exit_code: int
    sample: str
    #: Prose of the section holding the sample, fences left out.
    prose: str
    #: The repository edit the sample needs, ``None`` for the tutorial as written.
    state: str | None = None

    def __str__(self) -> str:
        return f"{self.page}:{self.line}: {self.command}"


def _fenced_lines(text: str) -> set[int]:
    """Line numbers a fence occupies, its opening and closing markers included."""
    return {
        fence.line + offset for fence in iter_fences(text) for offset in range(len(fence.body) + 2)
    }


def section_prose(text: str, line: int) -> str:
    """The prose of the section holding *line*: its heading up to the next one, fences dropped."""
    lines = text.splitlines()
    fenced = _fenced_lines(text)
    headings = [
        n for n, raw in enumerate(lines, start=1) if n not in fenced and _HEADING.match(raw)
    ]
    start = max((n for n in headings if n <= line), default=1)
    end = min((n for n in headings if n > line), default=len(lines) + 1)
    return "\n".join(lines[n - 1] for n in range(start, end) if n not in fenced)


def heading_line(text: str, fragment: str) -> int:
    """The line of the first heading, outside any fence, that contains *fragment*."""
    fenced = _fenced_lines(text)
    for number, raw in enumerate(text.splitlines(), start=1):
        if number not in fenced and _HEADING.match(raw) and fragment in raw:
            return number
    raise LookupError(f"no heading contains {fragment!r}")


def stated_exit_codes(prose: str) -> set[int]:
    """Exit codes *prose* promises, written as ``exits `2```."""
    return {int(match["code"]) for match in _STATED_EXIT.finditer(prose)}


def outputs_in(text: str, page: str) -> list[DocOutput]:
    """Every output fence in *text* that carries an ``output-of`` attribute."""
    found: list[DocOutput] = []
    for fence in iter_fences(text):
        paired = _OUTPUT_OF.search(fence.info)
        if fence.language not in OUTPUT_LANGUAGES or paired is None:
            continue
        command = paired["command"]
        invocations = [
            argv for argv in map(normalise, split_invocations(command)) if argv is not None
        ]
        exit_code = _EXIT.search(fence.info)
        state = _STATE.search(fence.info)
        found.append(
            DocOutput(
                page=page,
                line=fence.line,
                language=fence.language,
                command=command,
                argv=invocations[0] if len(invocations) == 1 else None,
                exit_code=int(exit_code["code"]) if exit_code else 0,
                sample="\n".join(fence.body),
                prose=section_prose(text, fence.line),
                state=state["name"] if state else None,
            )
        )
    return found


def documented_outputs(paths: list[Path] | None = None) -> list[DocOutput]:
    """Every paired output sample in the documentation tree."""
    pages = sorted(paths if paths is not None else DOCS.rglob("*.md"))
    found: list[DocOutput] = []
    for page in pages:
        relative = page.relative_to(ROOT).as_posix()
        found.extend(outputs_in(page.read_text(encoding="utf-8"), relative))
    return found


#: Pairing is opt-in, so the guard below reads every fence a sample could sit
#: in: the two languages ``output-of`` accepts, and none at all.
GUARDED_LANGUAGES = OUTPUT_LANGUAGES | {""}
#: Lines only opentide's renderer starts: ``emit_result``'s outcome glyphs and
#: severity words, ``emit_deprecation``'s word, a phase header, and the labels
#: older releases printed (``OK``, ``SKIPPED``, ``WARNING``, ``FATAL``).
_CLI_LINE = re.compile(
    r"^\s*(?:(?:OK|SKIPPED|WARNING|DEPRECATED|[✓✗!→])\s|(?:error|warning|Skipped):\s"
    r"|FATAL\b|==\s.*\s==\s*$)"
)
#: A key of the result envelope every ``--json`` command writes.
_ENVELOPE_KEY = re.compile(r'"(?:ok|status)"\s*:')
#: A sample that shows output no command in the golden repository can print.
_ILLUSTRATIVE = re.compile(r"(?:^|\s)illustrative(?=\s|$)")


def looks_like_cli_output(body: tuple[str, ...] | list[str]) -> bool:
    """Whether *body* reads like something ``opentide`` printed."""
    if _ENVELOPE_KEY.search("\n".join(body)):
        return True
    return any(_CLI_LINE.match(line) for line in body)


def unchecked_output_fences(text: str) -> list[CodeFence]:
    """Fences in *text* that read like CLI output but name no command and are not illustrative."""
    return [
        fence
        for fence in iter_fences(text)
        if fence.language in GUARDED_LANGUAGES
        and looks_like_cli_output(fence.body)
        and not (fence.language in OUTPUT_LANGUAGES and _OUTPUT_OF.search(fence.info))
        and not _ILLUSTRATIVE.search(fence.info)
    ]


def fenced_blocks(page: Path, language: str) -> list[str]:
    """Every fenced block in *page* tagged with *language*, in document order."""
    blocks: list[list[str]] = []
    previous = -1
    for block_language, number, raw in _iter_fenced(page.read_text(encoding="utf-8")):
        if number != previous + 1:
            blocks.append([])
        previous = number
        if block_language == language:
            blocks[-1].append(raw)
        elif blocks and not blocks[-1]:
            blocks.pop()
    return ["\n".join(block) for block in blocks if block]


#: One command of the catalogue: ``path``, ``options``, ``arguments``, ``subcommands``.
Command = dict[str, Any]


def _commands() -> dict[str, Command]:
    commands: dict[str, Command] = {command["path"]: command for command in catalogue()["commands"]}
    root_children = sorted({path.split(" ")[0] for path in commands})
    commands[""] = {
        "path": "",
        "options": catalogue()["global_options"],
        "arguments": [],
        "subcommands": root_children,
        "group": True,
    }
    return commands


def _option_lookup(command: Command) -> dict[str, dict[str, Any]]:
    lookup: dict[str, dict[str, Any]] = {}
    for option in command["options"]:
        for flag in (*option["flags"], *option["secondary_flags"]):
            lookup[flag] = option
    return lookup


def _is_placeholder(value: str) -> bool:
    return any(marker in value for marker in ("<", "$", "...", "/path/to/"))


def _choice_problem(param: dict[str, Any], value: str, where: str) -> str | None:
    """Explain why *value* is not one of *param*'s choices, if it has any."""
    choices = param.get("choices")
    # Only a `choice` parameter refuses other values while parsing; a string the
    # command checks itself (`info rulez`) is the command's usage error.
    if not choices or param.get("type") != "choice" or _is_placeholder(value):
        return None
    names = [str(choice) for choice in choices]
    if value in names:
        return None
    flags = param.get("flags") or []
    label = flags[0] if flags else param["name"]
    return f"{where!r} {label} does not accept {value!r} (choose from {', '.join(names)})"


_SHELL_FLAGS = frozenset({"--install-completion", "--show-completion"})


def resolve(argv: tuple[str, ...]) -> list[str]:
    """Return the reasons *argv* would not parse, empty when it is valid.

    Checks what the command line would reject before running anything: unknown
    commands and options, an option missing its value, a flag given ``=value``,
    a value outside its choices, and too few or too many positional arguments.
    """
    commands = _commands()
    hoisted = hoisted_flags()
    command = commands[""]
    path = ["opentide"]
    problems: list[str] = []
    positionals: list[str] = []
    asked_for_help = False
    index = 0
    tokens = list(argv)
    while index < len(tokens):
        token = tokens[index]
        index += 1
        where = " ".join(path)
        if token == "--":
            positionals.extend(tokens[index:])
            break
        if token.startswith("-") and token != "-":
            if token == "--help":
                asked_for_help = True
                continue
            name, separator, inline = token.partition("=")
            param = _option_lookup(command).get(name)
            if param is None and token in hoisted:
                continue
            if param is None and name in _SHELL_FLAGS and path == ["opentide"]:
                if index < len(tokens) and tokens[index] in SHELLS:
                    index += 1
                continue
            if param is None:
                problems.append(f"{where!r} has no option {name!r}")
                continue
            if param["is_flag"]:
                if separator:
                    problems.append(f"{where!r} {name} is a flag and takes no value")
                continue
            if separator:
                value = inline
            elif index < len(tokens):
                value = tokens[index]
                index += 1
            else:
                problems.append(f"{where!r} {name} requires a value")
                continue
            if problem := _choice_problem(param, value, where):
                problems.append(problem)
            continue
        if command.get("subcommands"):
            child = " ".join([*path[1:], token])
            sub = commands.get(child)
            if sub is None and path == ["opentide", "generate"]:
                phase_tokens = [
                    token,
                    *[item for item in tokens[index:] if not item.startswith("-")],
                ]
                unknown = [name for name in phase_tokens if name not in GENERATE_PHASES]
                if unknown:
                    problems.append(f"{where!r} has no subcommand {unknown[0]!r}")
                return problems
            if sub is None and _hidden_command(child):
                # A hidden command (a deprecated shim, `deploy metadata`) is not
                # in the catalogue: it exists, and its own options go unchecked.
                return problems
            if sub is None:
                problems.append(f"{where!r} has no subcommand {token!r}")
                return problems
            command = sub
            path.append(token)
            continue
        positionals.append(token)

    where = " ".join(path)
    arguments = command["arguments"]
    if not any(argument.get("multiple") for argument in arguments) and len(positionals) > len(
        arguments
    ):
        problems.append(
            f"{where!r} takes {len(arguments)} argument(s), documented with {len(positionals)}"
        )
    for param, value in zip(arguments, positionals, strict=False):
        if not param.get("multiple") and (problem := _choice_problem(param, value, where)):
            problems.append(problem)
    required = [param for param in arguments if param.get("required")]
    if not asked_for_help and len(positionals) < len(required):
        missing = [param["name"] for param in required][len(positionals) :]
        problems.append(f"{where!r} is missing required argument(s): {', '.join(missing)}")
    return problems
