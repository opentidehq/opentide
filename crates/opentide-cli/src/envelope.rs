//! The JSON envelope every `--json` document carries (`docs/cli/json-output.md`).
//!
//! Key order is fixed, as part of the `--json` contract: the command's own
//! keys, then `ok`, `status`, `message`, `warnings` when there are any, then
//! `schema_version`, `command`, `duration_ms`, `exit_code`, `summary`,
//! `next_actions` and `failure`. A non-zero exit always carries an `error`
//! string: where the command put it, else after `message`; `failure` is
//! `null` exactly when the exit code is 0, and a failed run never exits 0.
//! Proved with Verus (`envelope`, #2633): `docs/internal/proofs.md`.

use crate::commands::result::{ExitCode, Status, effective_exit};
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use opentide_core::json::lemma_index_of;
#[cfg(verus_keep_ghost)]
use opentide_core::json::{index_of, keys_of, unique_keys};
use vstd::prelude::*;

// The envelope, proved with Verus (#2633, `.agents/skills/verus/SKILL.md`),
// over opentide-core's model of an object (its members in order, each key
// once: `json::insert_member`, `index_of`). `envelope`, which
// `Outcome::document` runs on every outcome, whoever built it: the members are
// the command's own keys without the envelope's (`without`), in their order,
// then the envelope's fields in `trailer`'s order; `ok` is the status not
// failed; a failed run never exits 0 (`effective_exit`); `failure` is `null`
// exactly when the exit is 0; a non-zero exit has an `error` that is a string
// (the command's own, else the envelope's after `message`). A normal build
// erases the specs and proofs.

/// Bumped only when an existing key changes meaning, which the contract forbids.
#[verus_verify]
pub const SCHEMA_VERSION: i64 = 1;

/// Whether the document needs an `error` the command did not write: the run
/// exits non-zero and its own keys have no `error` string.
#[verus_spec(r =>
    ensures
        r == (exit != ExitCode::Success && !has_error),
        exit.number() != 0 ==> (r || has_error),
)]
pub fn needs_error(exit: ExitCode, has_error: bool) -> bool {
    !exit.is_success() && !has_error
}

/// What follows the command's own keys in an envelope, in the documented
/// order.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Field {
    /// `ok`.
    Ok,
    /// `status`.
    Status,
    /// `message`.
    Message,
    /// `error`, when the exit is non-zero and the command wrote none.
    Error,
    /// `schema_version`.
    SchemaVersion,
    /// `command`.
    Command,
    /// `duration_ms`.
    DurationMs,
    /// `exit_code`.
    ExitCodeField,
    /// `summary`.
    Summary,
    /// `next_actions`.
    NextActions,
    /// `failure`.
    Failure,
}

#[verus_verify]
impl Field {
    /// The field's key in the document.
    #[verus_spec(r => ensures r@ == key_of(self))]
    pub fn key(self) -> &'static str {
        match self {
            Field::Ok => "ok",
            Field::Status => "status",
            Field::Message => "message",
            Field::Error => "error",
            Field::SchemaVersion => "schema_version",
            Field::Command => "command",
            Field::DurationMs => "duration_ms",
            Field::ExitCodeField => "exit_code",
            Field::Summary => "summary",
            Field::NextActions => "next_actions",
            Field::Failure => "failure",
        }
    }
}

/// `members` without the keys of `fields`, in their order, then `fields`.
#[expect(clippy::len_zero, reason = "Verus reasons about `len`, not `is_empty`")]
#[verus_spec(
    requires
        keys_of(fields@).no_duplicates(),
    ensures
        final(members)@ == without(old(members)@, keys_of(fields@)) + fields@,
        fields@.len() > 0 ==> unique_keys(final(members)@),
)]
fn place(members: &mut Object, fields: Vec<(String, Json)>) {
    proof_decl! { let ghost start = members@; }
    proof_decl! { let ghost all = fields@; }
    proof_decl! { let ghost keys = keys_of(all); }
    proof! {
        lemma_without_none(start);
        assert(keys.take(0) =~= Seq::<Seq<char>>::empty());
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fields@ == all,
            keys == keys_of(all),
            0 <= i <= fields.len(),
            members@ == without(start, keys.take(i as int)),
        decreases fields.len() - i,
    ))]
    while i < fields.len() {
        proof_decl! { let ghost before = members@; }
        members.take(fields[i].0.as_str());
        proof! {
            lemma_remove_is_without(before, keys[i as int]);
            lemma_without_twice(start, keys.take(i as int), keys[i as int]);
            assert(keys.take(i as int).push(keys[i as int]) =~= keys.take(i + 1));
        }
        i += 1;
    }
    proof! {
        assert(keys.take(fields.len() as int) =~= keys);
        lemma_without_keys(start, keys);
    }
    proof_decl! { let ghost kept = members@; }
    let mut fields = fields;
    proof_decl! { let ghost mut j: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            keys == keys_of(all),
            keys.no_duplicates(),
            kept == without(start, keys),
            forall|m: int| 0 <= m < kept.len() ==> !keys.contains(#[trigger] kept[m].0@),
            0 <= j <= all.len(),
            fields@ == all.skip(j),
            members@ == kept + all.take(j),
            j > 0 ==> unique_keys(members@),
        decreases fields.len(),
    ))]
    while fields.len() > 0 {
        let (key, value) = fields.remove(0);
        proof! {
            assert(all[j] == (key, value));
            assert(keys[j] == key@);
            assert(!keys_of(members@).contains(key@)) by {
                if keys_of(members@).contains(key@) {
                    let m = choose|m: int|
                        0 <= m < keys_of(members@).len() && keys_of(members@)[m] == key@;
                    if m < kept.len() {
                        assert(members@[m] == kept[m]);
                        assert(keys.contains(key@));
                    } else {
                        assert(members@[m] == all[m - kept.len()]);
                        assert(keys[m - kept.len()] == keys[j]);
                    }
                }
            }
            lemma_index_of(members@, key@);
        }
        members.put(key, value);
        proof! {
            assert(members@ =~= kept + all.take(j + 1));
            j = j + 1;
            assert(fields@ =~= all.skip(j));
        };
    }
    proof! {
        assert(all.take(j) =~= all);
    };
}

/// The values the envelope writes beyond `ok`, `schema_version` and
/// `exit_code`.
#[verus_verify]
pub struct Parts {
    /// `status`.
    pub status: Json,
    /// `message`.
    pub message: String,
    /// `error`, when the envelope writes one.
    pub error: String,
    /// `command`.
    pub command: Json,
    /// `duration_ms`.
    pub duration_ms: i64,
    /// `summary`.
    pub summary: Object,
    /// `next_actions`.
    pub next_actions: Json,
    /// `failure`'s members, when the run exits non-zero.
    pub failure: Object,
}

/// The envelope after the command's own `members`, for a run whose status
/// failed or not, that asked to exit `exit`. Returns the exit the process
/// exits with.
#[expect(clippy::cast_lossless, reason = "Verus reasons about `as`, not `From`")]
#[verus_spec(r =>
    ensures
        failed ==> r.number() != 0,
        !failed ==> r == exit,
        failed && exit != ExitCode::Success ==> r == exit,
        ({
            let error = r != ExitCode::Success && !has_error_string(old(members)@);
            let kept = without(old(members)@, trailer_keys(error));
            let n = kept.len();
            let k = trailer_keys(error).len();
            &&& final(members)@.len() == n + k
            &&& final(members)@.take(n as int) == kept
            &&& keys_of(final(members)@.skip(n as int)) == trailer_keys(error)
            &&& unique_keys(final(members)@)
            &&& final(members)@[n as int].1 == Json::Bool(!failed)
            &&& final(members)@[n + k - 4].1 == Json::Int(r.number() as i64)
            &&& (final(members)@[n + k - 1].1 is Null <==> r == ExitCode::Success)
            &&& r != ExitCode::Success ==> has_error_string(final(members)@)
        }),
)]
pub fn envelope(members: &mut Object, failed: bool, exit: ExitCode, parts: Parts) -> ExitCode {
    let r = effective_exit(failed, exit);
    let has_error = matches!(members.member("error"), Some(Json::Str(_)));
    let error = needs_error(r, has_error);
    let mut fields: Vec<(String, Json)> = Vec::new();
    fields.push((Field::Ok.key().to_owned(), Json::Bool(!failed)));
    fields.push((Field::Status.key().to_owned(), parts.status));
    fields.push((Field::Message.key().to_owned(), Json::Str(parts.message)));
    if error {
        fields.push((Field::Error.key().to_owned(), Json::Str(parts.error)));
    }
    fields.push((
        Field::SchemaVersion.key().to_owned(),
        Json::Int(SCHEMA_VERSION),
    ));
    fields.push((Field::Command.key().to_owned(), parts.command));
    fields.push((
        Field::DurationMs.key().to_owned(),
        Json::Int(parts.duration_ms),
    ));
    fields.push((
        Field::ExitCodeField.key().to_owned(),
        Json::Int(r.code() as i64),
    ));
    fields.push((Field::Summary.key().to_owned(), Json::Object(parts.summary)));
    fields.push((Field::NextActions.key().to_owned(), parts.next_actions));
    let failure = if r.is_success() {
        Json::Null
    } else {
        Json::Object(parts.failure)
    };
    fields.push((Field::Failure.key().to_owned(), failure));
    proof_decl! { let ghost before = members@; }
    proof_decl! { let ghost written = fields@; }
    proof! {
        assert(keys_of(written) =~= trailer_keys(error));
        lemma_trailer_keys(error);
    }
    place(members, fields);
    proof! {
        let kept = without(before, trailer_keys(error));
        let n = kept.len();
        assert(members@.take(n as int) =~= kept);
        assert(members@.skip(n as int) =~= written);
        if r != ExitCode::Success {
            lemma_error_string(before, written, error);
        }
    }
    r
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The key each field has in the document.
pub open spec fn key_of(field: Field) -> Seq<char> {
    match field {
        Field::Ok => "ok"@,
        Field::Status => "status"@,
        Field::Message => "message"@,
        Field::Error => "error"@,
        Field::SchemaVersion => "schema_version"@,
        Field::Command => "command"@,
        Field::DurationMs => "duration_ms"@,
        Field::ExitCodeField => "exit_code"@,
        Field::Summary => "summary"@,
        Field::NextActions => "next_actions"@,
        Field::Failure => "failure"@,
    }
}

/// The fields after the command's own keys, in the documented order: `ok`,
/// `status`, `message`, `error` when `error`, then `schema_version`,
/// `command`, `duration_ms`, `exit_code`, `summary`, `next_actions`,
/// `failure`.
pub open spec fn trailer(error: bool) -> Seq<Field> {
    seq![Field::Ok, Field::Status, Field::Message].add(
        if error {
            seq![Field::Error]
        } else {
            Seq::empty()
        },
    ).add(
        seq![
            Field::SchemaVersion,
            Field::Command,
            Field::DurationMs,
            Field::ExitCodeField,
            Field::Summary,
            Field::NextActions,
            Field::Failure,
        ],
    )
}

/// The keys of [`trailer`], in its order.
pub open spec fn trailer_keys(error: bool) -> Seq<Seq<char>> {
    trailer(error).map_values(|field: Field| key_of(field))
}

/// `members` without those whose key is one of `keys`, in their order.
pub open spec fn without(members: Seq<(String, Json)>, keys: Seq<Seq<char>>) -> Seq<(String, Json)>
    decreases members.len(),
{
    if members.len() == 0 {
        members
    } else {
        let rest = without(members.drop_last(), keys);
        if keys.contains(members.last().0@) {
            rest
        } else {
            rest.push(members.last())
        }
    }
}

/// Whether the member under `error` is a string.
pub open spec fn has_error_string(members: Seq<(String, Json)>) -> bool {
    index_of(members, "error"@) matches Some(i) && members[i].1 is Str
}

/// Two fields have two keys.
proof fn lemma_keys_distinct(a: Field, b: Field)
    ensures
        a != b ==> key_of(a) != key_of(b),
{
    reveal_strlit("ok");
    reveal_strlit("status");
    reveal_strlit("message");
    reveal_strlit("error");
    reveal_strlit("schema_version");
    reveal_strlit("command");
    reveal_strlit("duration_ms");
    reveal_strlit("exit_code");
    reveal_strlit("summary");
    reveal_strlit("next_actions");
    reveal_strlit("failure");
    if a != b {
        assert(key_of(a).len() != key_of(b).len() || key_of(a)[0] != key_of(b)[0] || key_of(a)[1]
            != key_of(b)[1] || key_of(a)[2] != key_of(b)[2]);
    }
}

/// [`trailer_keys`] holds each key once, and `error` only with an `error`.
proof fn lemma_trailer_keys(error: bool)
    ensures
        trailer_keys(error).no_duplicates(),
        trailer_keys(error).contains("error"@) == error,
{
    let t = trailer(error);
    let k = trailer_keys(error);
    assert forall|i: int, j: int| 0 <= i < j < k.len() implies k[i] != k[j] by {
        lemma_keys_distinct(t[i], t[j]);
    }
    if k.contains("error"@) {
        let i = choose|i: int| 0 <= i < k.len() && k[i] == "error"@;
        lemma_keys_distinct(t[i], Field::Error);
    }
    if error {
        assert(k[3] == "error"@);
    }
}

/// `x` is in `keys.push(k)` exactly when it is in `keys` or is `k`.
proof fn lemma_push_contains(keys: Seq<Seq<char>>, k: Seq<char>, x: Seq<char>)
    ensures
        keys.push(k).contains(x) == (keys.contains(x) || x == k),
{
    if keys.contains(x) {
        let i = choose|i: int| 0 <= i < keys.len() && keys[i] == x;
        assert(keys.push(k)[i] == x);
    }
    if x == k {
        assert(keys.push(k)[keys.len() as int] == x);
    }
    if keys.push(k).contains(x) {
        let i = choose|i: int| 0 <= i < keys.push(k).len() && keys.push(k)[i] == x;
        if i < keys.len() {
            assert(keys[i] == x);
        }
    }
}

/// No key: every member stays.
proof fn lemma_without_none(members: Seq<(String, Json)>)
    ensures
        without(members, Seq::empty()) == members,
    decreases members.len(),
{
    if members.len() > 0 {
        lemma_without_none(members.drop_last());
        assert(members.drop_last().push(members.last()) =~= members);
    }
}

/// What stays has no key of `keys`.
proof fn lemma_without_keys(members: Seq<(String, Json)>, keys: Seq<Seq<char>>)
    ensures
        forall|i: int|
            0 <= i < without(members, keys).len() ==> !keys.contains(
                #[trigger] without(members, keys)[i].0@,
            ),
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        lemma_without_keys(rest, keys);
        let w = without(rest, keys);
        let r = without(members, keys);
        assert forall|i: int| 0 <= i < r.len() implies !keys.contains(#[trigger] r[i].0@) by {
            if i < w.len() {
                assert(r[i] == w[i]);
            }
        }
    }
}

/// A member whose key is not one of `keys` stays, and is found by its key.
proof fn lemma_without_keeps(members: Seq<(String, Json)>, keys: Seq<Seq<char>>, k: Seq<char>)
    requires
        !keys.contains(k),
    ensures
        index_of(members, k) matches Some(i) ==> index_of(without(members, keys), k) matches Some(j)
            && 0 <= j < without(members, keys).len() && without(members, keys)[j] == members[i],
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        let last = members.last();
        lemma_without_keeps(rest, keys, k);
        lemma_index_of(members, k);
        lemma_index_of(rest, k);
        let w = without(rest, keys);
        if last.0@ != k {
            if let Some(i) = index_of(rest, k) {
                assert(members[i] == rest[i]);
            }
        }
        if last.0@ == k {
            assert(without(members, keys) == w.push(last));
            assert(w.push(last).drop_last() =~= w);
            assert(index_of(w.push(last), k) == Some(w.len() as int));
        } else if keys.contains(last.0@) {
            assert(without(members, keys) == w);
        } else {
            assert(without(members, keys) == w.push(last));
            assert(w.push(last).drop_last() =~= w);
            assert(index_of(w.push(last), k) == index_of(w, k));
        }
    }
}

/// Removing the member with key `k` from members with unique keys leaves
/// them without `k`.
proof fn lemma_remove_is_without(members: Seq<(String, Json)>, k: Seq<char>)
    requires
        unique_keys(members),
    ensures
        match index_of(members, k) {
            Some(i) => members.remove(i) == without(members, seq![k]),
            None => members == without(members, seq![k]),
        },
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        let last = members.last();
        assert(unique_keys(rest)) by {
            assert forall|i: int, j: int| 0 <= i < j < rest.len() implies #[trigger] rest[i].0@
                != #[trigger] rest[j].0@ by {
                assert(rest[i] == members[i] && rest[j] == members[j]);
            }
        }
        lemma_remove_is_without(rest, k);
        lemma_push_contains(Seq::empty(), k, last.0@);
        assert(seq![k] =~= Seq::<Seq<char>>::empty().push(k));
        if last.0@ == k {
            lemma_index_of(rest, k);
            if keys_of(rest).contains(k) {
                let j = choose|j: int| 0 <= j < keys_of(rest).len() && keys_of(rest)[j] == k;
                assert(members[j].0@ == members[members.len() - 1].0@);
            }
            assert(members.remove(members.len() - 1) =~= rest);
        } else {
            match index_of(rest, k) {
                Some(i) => {
                    lemma_index_of(rest, k);
                    assert(members.remove(i) =~= rest.remove(i).push(last));
                },
                None => {
                    assert(rest.push(last) =~= members);
                },
            }
        }
    }
}

/// Leaving out `keys`, then `k`, leaves out `keys.push(k)`.
proof fn lemma_without_twice(members: Seq<(String, Json)>, keys: Seq<Seq<char>>, k: Seq<char>)
    ensures
        without(without(members, keys), seq![k]) == without(members, keys.push(k)),
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        let last = members.last();
        lemma_without_twice(rest, keys, k);
        lemma_push_contains(keys, k, last.0@);
        lemma_push_contains(Seq::empty(), k, last.0@);
        assert(seq![k] =~= Seq::<Seq<char>>::empty().push(k));
        let w = without(rest, keys);
        assert(w.push(last).drop_last() =~= w);
    }
}

/// The members the envelope leaves have an `error` string: the command's own,
/// or the one `written` puts after `message`.
proof fn lemma_error_string(before: Seq<(String, Json)>, written: Seq<(String, Json)>, error: bool)
    requires
        keys_of(written) == trailer_keys(error),
        unique_keys(without(before, trailer_keys(error)) + written),
        error ==> written[3].1 is Str,
        !error ==> has_error_string(before),
    ensures
        has_error_string(without(before, trailer_keys(error)) + written),
{
    let keys = trailer_keys(error);
    let kept = without(before, keys);
    let all = kept + written;
    lemma_trailer_keys(error);
    lemma_index_of(all, "error"@);
    let at = if error {
        assert(keys[3] == key_of(Field::Error));
        assert(written[3].0@ == keys_of(written)[3]);
        kept.len() + 3int
    } else {
        lemma_index_of(before, "error"@);
        lemma_without_keeps(before, keys, "error"@);
        let j = index_of(kept, "error"@)->Some_0;
        lemma_index_of(kept, "error"@);
        j
    };
    assert(all[at].0@ == "error"@ && all[at].1 is Str);
    assert(keys_of(all)[at] == "error"@);
}

} // verus!

/// Puts a run's `warnings` in a document's members, after `message`. A
/// command that wrote `warnings` among its own keys keeps them: the run's
/// come first, then the command's that are not already there; a `warnings`
/// that is not an array is kept as one entry.
///
/// With no run warnings the members are untouched, so the command's own
/// `warnings` stay where it put them. With some, the key moves to just after
/// `message` (the end when there is no `message`).
pub fn put_warnings(members: &mut Object, warnings: &[String]) {
    if warnings.is_empty() {
        return;
    }
    let mut all: Vec<Json> = warnings.iter().map(Json::str).collect();
    let own = match members.shift_remove("warnings") {
        Some(Json::Array(own)) => own,
        Some(other) => vec![other],
        None => Vec::new(),
    };
    for item in own {
        if !all.contains(&item) {
            all.push(item);
        }
    }
    let at = members
        .get_index_of("message")
        .map_or(members.len(), |at| at + 1);
    members.shift_insert(at, "warnings".into(), Json::Array(all));
}

/// Exit code of every usage error.
pub const USAGE_EXIT_CODE: i32 = 2;
/// Exit code of an unexpected error (`internal`).
pub const CRASH_EXIT_CODE: i32 = 1;
/// Exit code of a run stopped by Ctrl-C: 128 + SIGINT.
pub const INTERRUPTED_EXIT_CODE: i32 = 130;
/// The exit code of a run that did part of its work (`share`'s partial push).
pub const PARTIAL_EXIT_CODE: i32 = 3;

/// `failure.code` values the framework produces.
pub mod code {
    /// No such command.
    pub const USAGE_UNKNOWN_COMMAND: &str = "usage_unknown_command";
    /// No such option for that command.
    pub const USAGE_UNKNOWN_OPTION: &str = "usage_unknown_option";
    /// A value outside the accepted ones.
    pub const USAGE_INVALID_CHOICE: &str = "usage_invalid_choice";
    /// A value that cannot be used.
    pub const USAGE_INVALID_VALUE: &str = "usage_invalid_value";
    /// A required option or argument is missing.
    pub const USAGE_MISSING_OPTION: &str = "usage_missing_option";
    /// Another usage error.
    pub const USAGE_ERROR: &str = "usage_error";
    /// An unexpected error: a bug in opentide.
    pub const INTERNAL: &str = "internal";
}

/// Why a command did not exit 0.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Failure {
    /// Stable snake_case code.
    pub code: String,
    /// The error message.
    pub message: String,
    /// The input at fault (`--type`, the mistyped command).
    pub argument: Option<String>,
    /// The closest valid value.
    pub suggestion: Option<String>,
    /// With `internal`: the crash log's path.
    pub crash_log: Option<String>,
}

impl Failure {
    /// A failure with `code` and `message` and nothing else.
    pub fn new(code: &str, message: impl Into<String>) -> Failure {
        Failure {
            code: code.to_owned(),
            message: message.into(),
            ..Failure::default()
        }
    }

    /// The `failure` object.
    pub fn to_json(&self) -> Json {
        Json::Object(self.to_object())
    }

    /// The `failure` object's members.
    pub fn to_object(&self) -> Object {
        Object::from(
            [
                ("code", Json::str(&self.code)),
                ("message", Json::str(&self.message)),
                ("argument", Json::opt_str(self.argument.clone())),
                ("suggestion", Json::opt_str(self.suggestion.clone())),
                ("crash_log", Json::opt_str(self.crash_log.clone())),
            ]
            .map(|(key, value)| (key.to_owned(), value)),
        )
    }
}

/// A command worth running next, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NextAction {
    /// The command line, `opentide ...`.
    pub command: String,
    /// Why.
    pub reason: String,
}

impl NextAction {
    /// A next action.
    pub fn new(command: impl Into<String>, reason: impl Into<String>) -> NextAction {
        NextAction {
            command: command.into(),
            reason: reason.into(),
        }
    }
}

/// `opentide x` as a JSON reader runs it: `opentide --json x`.
pub fn json_command(command: &str) -> String {
    let words: Vec<&str> = command.split_whitespace().collect();
    if words.first() != Some(&"opentide") || words.contains(&"--json") {
        return command.to_owned();
    }
    // After the prefix, not re-joined by words: a quoted path may hold
    // runs of spaces.
    match command.strip_prefix("opentide ") {
        Some(rest) => format!("opentide --json {rest}"),
        None => "opentide --json".to_owned(),
    }
}

/// A command's result, before it is printed.
#[derive(Clone, Debug, PartialEq)]
pub struct Outcome {
    /// The command path (`validate query`); empty when none was recognised.
    pub command: String,
    /// `completed`, `passed`, `issues`, `skipped` or `failed`.
    pub status: Status,
    /// The outcome in one sentence.
    pub message: String,
    /// The command's own keys, in order.
    pub data: Object,
    /// The exit code the command asked for; the process exits with
    /// [`Outcome::exit`], which never exits 0 for a failed run.
    pub exit_code: ExitCode,
    /// Counts behind the outcome.
    pub summary: Object,
    /// What to run next.
    pub next_actions: Vec<NextAction>,
    /// Why it failed. The document writes it exactly when the run exits
    /// non-zero ([`Outcome::exit`]), with a default when it is `None`.
    pub failure: Option<Failure>,
}

impl Outcome {
    /// A failed run: `error` and `message` are the failure's message.
    pub fn failed(command: &str, exit_code: ExitCode, failure: Failure) -> Outcome {
        Outcome {
            command: command.to_owned(),
            status: Status::Failed,
            message: failure.message.clone(),
            data: Object::from([("error".to_owned(), Json::str(&failure.message))]),
            exit_code,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: Some(failure),
        }
    }

    /// Whether the run succeeded: its status is not [`Status::Failed`].
    pub fn ok(&self) -> bool {
        !self.status.is_failed()
    }

    /// The code the process exits with: [`Outcome::exit_code`], except that a
    /// failed run never exits 0 (it exits [`ExitCode::Failure`]).
    pub fn exit(&self) -> ExitCode {
        effective_exit(self.status.is_failed(), self.exit_code)
    }

    /// The document, with `duration_ms` as given: the command's own keys,
    /// then the envelope's fields (`envelope`, proved: their documented
    /// order after the command's keys, `ok` the status not failed, a failed
    /// run never exiting 0, `failure` written exactly when the exit is not 0,
    /// and an `error` string on every non-zero exit).
    pub fn document(&self, duration_ms: i64) -> Json {
        let mut members: Object = self.data.clone();
        let failure = self.failure.clone().unwrap_or_else(|| {
            Failure::new(self.status.default_failure_code(), self.message.clone())
        });
        let error = if self.message.is_empty() {
            failure.message.clone()
        } else {
            self.message.clone()
        };
        let parts = Parts {
            status: Json::str(self.status.as_str()),
            message: self.message.clone(),
            error,
            command: Json::str(&self.command),
            duration_ms,
            summary: self.summary.clone(),
            next_actions: Json::Array(
                self.next_actions
                    .iter()
                    .map(|action| {
                        Json::object([
                            ("command", Json::Str(json_command(&action.command))),
                            ("reason", Json::str(&action.reason)),
                        ])
                    })
                    .collect(),
            ),
            failure: failure.to_object(),
        };
        envelope(&mut members, self.status.is_failed(), self.exit_code, parts);
        Json::Object(members)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json::document_text;

    /// `ok`, the outcome's kind and the document's `ok` and `status` read one
    /// status: they cannot disagree (#1949).
    #[test]
    fn ok_and_the_kind_agree_with_the_status_for_every_status() {
        for status in [
            Status::Completed,
            Status::Passed,
            Status::Issues,
            Status::Skipped,
            Status::Failed,
            Status::Other("success".to_owned()),
            Status::Other("réussi 😀".to_owned()),
        ] {
            let mut outcome = Outcome::failed("x", ExitCode::Failure, Failure::new("c", "m"));
            outcome.status = status.clone();
            let failed = status == Status::Failed;
            assert_eq!(outcome.ok(), !failed, "{status:?}");
            assert_eq!(status.is_failed(), failed, "{status:?}");
            assert_eq!(
                crate::render::outcome::OutcomeKind::of(outcome.status.as_str(), outcome.ok())
                    == crate::render::outcome::OutcomeKind::Failed,
                failed,
                "{status:?}"
            );
            let doc = outcome.document(0);
            assert_eq!(doc.get("ok"), Some(&Json::Bool(!failed)), "{status:?}");
            assert_eq!(doc.get("status"), Some(&Json::str(status.as_str())));
        }
    }

    #[test]
    fn every_exit_code_prints_its_number() {
        let mut outcome = Outcome::failed("x", ExitCode::Failure, Failure::new("c", "m"));
        // Not failed: a failed run never exits 0.
        outcome.status = Status::Issues;
        for (exit, code) in [
            (ExitCode::Success, 0),
            (ExitCode::Failure, 1),
            (ExitCode::Usage, 2),
            (ExitCode::Partial, 3),
            (ExitCode::Interrupted, 130),
        ] {
            outcome.exit_code = exit;
            assert_eq!(outcome.document(0).get("exit_code"), Some(&Json::Int(code)));
        }
    }

    #[test]
    fn framework_envelope_a_usage_error_document_keeps_its_key_order() {
        let mut failure = Failure::new(code::USAGE_UNKNOWN_COMMAND, "No such command 'valdiate'.");
        failure.argument = Some("valdiate".into());
        failure.suggestion = Some("validate".into());
        let outcome = Outcome::failed("", ExitCode::Usage, failure);
        assert_eq!(
            document_text(&outcome.document(0), false),
            "{\"error\":\"No such command 'valdiate'.\",\"ok\":false,\"status\":\"failed\",\
             \"message\":\"No such command 'valdiate'.\",\"schema_version\":1,\"command\":\"\",\
             \"duration_ms\":0,\"exit_code\":2,\"summary\":{},\"next_actions\":[],\
             \"failure\":{\"code\":\"usage_unknown_command\",\"message\":\"No such command 'valdiate'.\",\
             \"argument\":\"valdiate\",\"suggestion\":\"validate\",\"crash_log\":null}}\n"
        );
    }

    #[test]
    fn framework_envelope_error_follows_the_message_when_the_command_set_none() {
        let mut outcome = Outcome::failed(
            "generate exports",
            ExitCode::Failure,
            Failure::new("command_failed", "exports: broken"),
        );
        outcome.data = Object::from([("phase".to_owned(), Json::str("exports"))]);
        let text = document_text(&outcome.document(0), false);
        assert!(
            text.starts_with(
                "{\"phase\":\"exports\",\"ok\":false,\"status\":\"failed\",\
                 \"message\":\"exports: broken\",\"error\":\"exports: broken\",\"schema_version\":1,"
            ),
            "{text}"
        );
    }

    #[test]
    fn framework_envelope_a_success_has_no_error_and_a_null_failure() {
        let outcome = Outcome {
            command: "commands".into(),
            status: Status::Completed,
            message: "58 commands".into(),
            data: Object::from([("program".to_owned(), Json::str("opentide"))]),
            exit_code: ExitCode::Success,
            summary: Object::from([("commands".to_owned(), Json::Int(58))]),
            next_actions: vec![NextAction::new("opentide validate", "check")],
            failure: None,
        };
        let text = document_text(&outcome.document(3), false);
        assert_eq!(
            text,
            "{\"program\":\"opentide\",\"ok\":true,\"status\":\"completed\",\"message\":\"58 commands\",\
             \"schema_version\":1,\"command\":\"commands\",\"duration_ms\":3,\"exit_code\":0,\
             \"summary\":{\"commands\":58},\"next_actions\":[{\"command\":\"opentide --json validate\",\
             \"reason\":\"check\"}],\"failure\":null}\n"
        );
    }

    #[test]
    fn framework_envelope_a_non_zero_exit_always_carries_error() {
        let outcome = Outcome {
            command: "x".into(),
            status: Status::Issues,
            message: String::new(),
            data: Object::new(),
            exit_code: ExitCode::Failure,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: Some(Failure::new("issues_found", "found")),
        };
        let doc = outcome.document(0);
        assert_eq!(doc.get("error"), Some(&Json::str("found")));
        assert_eq!(doc.get("ok"), Some(&Json::Bool(true)));
    }

    /// A failed run never exits 0 (#2633): a result built as failed with
    /// `ExitCode::Success`, or an outcome whose status is failed with exit 0,
    /// exits 1, and its document says so, with a `failure` and an `error`.
    #[test]
    fn framework_envelope_a_failed_status_never_exits_zero() {
        let report =
            crate::commands::result::CommandResult::failed("broken", ExitCode::Success).report("x");
        let doc = report.outcome.document(0);
        assert_eq!(doc.get("ok"), Some(&Json::Bool(false)));
        assert_eq!(doc.get("exit_code"), Some(&Json::Int(1)));
        assert_eq!(doc.get("error"), Some(&Json::str("broken")));
        assert!(doc.get("failure").is_some_and(|f| !f.is_null()), "{doc:?}");

        let direct = Outcome {
            command: "x".into(),
            status: Status::Failed,
            message: "gone".into(),
            data: Object::new(),
            exit_code: ExitCode::Success,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: None,
        };
        let doc = direct.document(0);
        assert_eq!(doc.get("exit_code"), Some(&Json::Int(1)));
        assert_eq!(doc.get("error"), Some(&Json::str("gone")));
        assert!(doc.get("failure").is_some_and(|f| !f.is_null()), "{doc:?}");
    }

    /// A command's own `error` that is not a string does not stand in for
    /// the envelope's: a non-zero exit always has an `error` string (#2633).
    #[test]
    fn framework_envelope_an_own_null_error_is_replaced_on_a_non_zero_exit() {
        let mut outcome = Outcome::failed(
            "x",
            ExitCode::Failure,
            Failure::new("command_failed", "broken"),
        );
        outcome.data = Object::from([
            ("error".to_owned(), Json::Null),
            ("phase".to_owned(), Json::str("p")),
        ]);
        let doc = outcome.document(0);
        assert_eq!(doc.get("error"), Some(&Json::str("broken")));
        let text = document_text(&doc, false);
        assert!(
            text.starts_with(
                "{\"phase\":\"p\",\"ok\":false,\"status\":\"failed\",\"message\":\"broken\",\
                 \"error\":\"broken\",\"schema_version\":1,"
            ),
            "{text}"
        );
    }

    /// The envelope's fields follow the command's own keys, in the documented
    /// order, even when the command put one of them among its own (#2633).
    #[test]
    fn framework_envelope_fields_follow_the_commands_own_keys() {
        let outcome = Outcome {
            command: "x".into(),
            status: Status::Completed,
            message: "m".into(),
            data: Object::from([
                ("summary".to_owned(), Json::Int(1)),
                ("own".to_owned(), Json::Int(2)),
                ("status".to_owned(), Json::str("mine")),
            ]),
            exit_code: ExitCode::Success,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: None,
        };
        let doc = outcome.document(0);
        let keys: Vec<&str> = doc
            .as_object()
            .map(|members| members.keys().map(String::as_str).collect())
            .unwrap_or_default();
        assert_eq!(
            keys,
            [
                "own",
                "ok",
                "status",
                "message",
                "schema_version",
                "command",
                "duration_ms",
                "exit_code",
                "summary",
                "next_actions",
                "failure",
            ]
        );
        assert_eq!(doc.get("status"), Some(&Json::str("completed")));
    }

    #[test]
    fn framework_envelope_next_actions_read_as_a_json_reader_runs_them() {
        assert_eq!(
            json_command("opentide lint --fix"),
            "opentide --json lint --fix"
        );
        assert_eq!(json_command("opentide --json lint"), "opentide --json lint");
        assert_eq!(json_command("git status"), "git status");
        // A quoted path keeps its spaces.
        assert_eq!(
            json_command("opentide validate --file 'a  b.yaml'"),
            "opentide --json validate --file 'a  b.yaml'"
        );
        assert_eq!(json_command("opentide"), "opentide --json");
    }

    #[test]
    fn a_runs_warnings_join_the_commands_own() {
        let mut members = Object::new();
        members.insert("own".into(), Json::Int(1));
        members.insert(
            "warnings".into(),
            Json::Array(vec![Json::str("b"), Json::str("a")]),
        );
        members.insert("message".into(), Json::str("m"));
        members.insert("exit_code".into(), Json::Int(0));
        put_warnings(&mut members, &[]);
        assert_eq!(
            members.keys().collect::<Vec<_>>(),
            ["own", "warnings", "message", "exit_code"]
        );
        put_warnings(&mut members, &["a".to_owned(), "c".to_owned()]);
        assert_eq!(
            document_text(&Json::Object(members), false),
            "{\"own\":1,\"message\":\"m\",\"warnings\":[\"a\",\"c\",\"b\"],\"exit_code\":0}\n"
        );
        let mut plain = Object::new();
        plain.insert("message".into(), Json::str("m"));
        plain.insert("next".into(), Json::Null);
        put_warnings(&mut plain, &["w".to_owned()]);
        assert_eq!(
            plain.keys().collect::<Vec<_>>(),
            ["message", "warnings", "next"]
        );
        let mut odd = Object::new();
        odd.insert("warnings".into(), Json::str("own"));
        odd.insert("message".into(), Json::str("m"));
        put_warnings(&mut odd, &["w".to_owned()]);
        assert_eq!(
            document_text(&Json::Object(odd), false),
            "{\"message\":\"m\",\"warnings\":[\"w\",\"own\"]}\n"
        );
    }
}
