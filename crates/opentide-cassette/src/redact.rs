//! How a request or answer is normalised before it is recorded or compared,
//! so that no secret lands in a cassette and only what a client chooses to
//! send is compared.
//!
//! - **Transport headers** are left out: what the HTTP library adds, not the
//!   client (`Host`, `User-Agent`, `Accept-Encoding`, `Connection`,
//!   `Content-Length`, proxy headers), and `Accept: */*`, which means what
//!   no `Accept` header means. `requests`, `urllib` and reqwest each write
//!   their own; none of them is the platform's API.
//! - **Secret headers** keep their scheme and lose their value
//!   (`Authorization: Bearer REDACTED`): `Authorization`, cookies, and any
//!   header whose name speaks of a key, token, secret, password, signature
//!   or session.
//! - **URLs** lose their user info and the values of query parameters named
//!   so.
//! - **Bodies** lose the values of JSON keys and form fields named so, in
//!   place: the rest of the bytes stay as they were (what is compared, and
//!   how, is [`crate::replay`]'s).
//! - **Known secrets** (the values a scenario's credentials have) are
//!   replaced wherever they appear.

/// What replaces a secret.
pub const REDACTED: &str = "REDACTED";

/// Request headers a client's HTTP library writes, never compared or recorded.
pub const TRANSPORT_HEADERS: [&str; 13] = [
    "host",
    "user-agent",
    "accept-encoding",
    "connection",
    "content-length",
    "transfer-encoding",
    "te",
    "keep-alive",
    "proxy-connection",
    "proxy-authorization",
    "upgrade",
    "expect",
    crate::ORIGIN_HEADER,
];

/// Answer headers left out of a cassette: they describe one connection.
pub const RESPONSE_TRANSPORT_HEADERS: [&str; 5] = [
    "connection",
    "content-length",
    "transfer-encoding",
    "keep-alive",
    "date",
];

/// Header names whose value is always a secret.
const SECRET_HEADERS: [&str; 4] = [
    "authorization",
    "cookie",
    "set-cookie",
    "proxy-authorization",
];

/// Words that make a header, query parameter, JSON key or form field a secret.
const SECRET_WORDS: [&str; 11] = [
    "token",
    "secret",
    "password",
    "passwd",
    "apikey",
    "api_key",
    "api-key",
    "signature",
    "session",
    "credential",
    "private_key",
];

/// Authentication schemes kept in front of a redacted header value.
const SCHEMES: [&str; 8] = [
    "Bearer", "Basic", "ApiKey", "Token", "Key", "SSWS", "Digest", "Splunk",
];

/// Whether a header, parameter or key named *name* holds a secret.
pub fn is_secret_name(name: &str) -> bool {
    let lowered = name.to_ascii_lowercase();
    SECRET_HEADERS.contains(&lowered.as_str())
        || SECRET_WORDS.iter().any(|word| lowered.contains(word))
        || lowered == "key"
        || lowered.ends_with("-key")
        || lowered.ends_with("_key")
        || lowered == "code"
        || lowered == "sig"
        || lowered == "otp"
        || lowered == "pin"
}

/// The secrets of a run, replaced wherever they appear.
#[derive(Clone, Debug, Default)]
pub struct Redaction {
    secrets: Vec<String>,
}

impl Redaction {
    /// A redaction of these known secret values (empty ones ignored).
    pub fn new(secrets: impl IntoIterator<Item = String>) -> Self {
        let mut secrets: Vec<String> = secrets
            .into_iter()
            .filter(|secret| secret.len() >= 3)
            .collect();
        // Sorted for `dedup` only: the kernel masks secrets that contain or
        // overlap one another whole, whatever their order.
        secrets.sort();
        secrets.dedup();
        Self { secrets }
    }

    /// *text* with every known secret replaced.
    pub fn text(&self, text: &str) -> String {
        // Proved (`opentide_core::mask`, #2632): every byte an occurrence of a
        // secret covers is masked, those that overlap one another as one.
        // The sequential replace that was here left `CDEFGH` of `ABCDEFGH`
        // once `12345678AB` was replaced first.
        let secrets: Vec<&str> = self.secrets.iter().map(String::as_str).collect();
        opentide_core::mask::mask_secrets(text, &secrets, REDACTED)
    }

    /// A header value, redacted when its name or content is a secret.
    pub fn header(&self, name: &str, value: &str) -> String {
        if !is_secret_name(name) {
            return self.text(value);
        }
        let trimmed = value.trim();
        if let Some((scheme, _)) = trimmed.split_once(' ')
            && SCHEMES
                .iter()
                .any(|known| known.eq_ignore_ascii_case(scheme))
        {
            return format!("{scheme} {REDACTED}");
        }
        REDACTED.to_owned()
    }

    /// Request headers as recorded: transport headers left out, names in
    /// lower case, values redacted, sorted.
    pub fn request_headers<'a>(
        &self,
        headers: impl IntoIterator<Item = (&'a str, &'a str)>,
    ) -> Vec<(String, String)> {
        let mut out: Vec<(String, String)> = headers
            .into_iter()
            .map(|(name, value)| (name.to_ascii_lowercase(), value))
            .filter(|(name, _)| !TRANSPORT_HEADERS.contains(&name.as_str()))
            // `Accept: */*` says what no Accept header says (RFC 9110,
            // 12.5.1); `requests` and reqwest send it unasked, urllib not.
            .filter(|(name, value)| !(name == "accept" && value.trim() == "*/*"))
            .map(|(name, value)| {
                let value = self.header(&name, value);
                (name, value)
            })
            .collect();
        out.sort();
        out
    }

    /// Answer headers as recorded: per-connection headers left out, names
    /// in lower case, values redacted, in the order received.
    pub fn response_headers<'a>(
        &self,
        headers: impl IntoIterator<Item = (&'a str, &'a str)>,
    ) -> Vec<(String, String)> {
        headers
            .into_iter()
            .map(|(name, value)| (name.to_ascii_lowercase(), value))
            .filter(|(name, _)| !RESPONSE_TRANSPORT_HEADERS.contains(&name.as_str()))
            .map(|(name, value)| {
                let value = self.header(&name, value);
                (name, value)
            })
            .collect()
    }

    /// A URL with its user info and secret query values redacted.
    pub fn url(&self, raw: &str) -> String {
        let Ok(mut url) = url::Url::parse(raw) else {
            return self.text(raw);
        };
        if !url.username().is_empty() || url.password().is_some() {
            let _ = url.set_username(REDACTED);
            let _ = url.set_password(Some(REDACTED));
        }
        if let Some(query) = url.query() {
            let rewritten: Vec<String> = query
                .split('&')
                .map(|pair| match pair.split_once('=') {
                    Some((name, _)) if is_secret_name(&decode(name)) => {
                        format!("{name}={REDACTED}")
                    }
                    _ => pair.to_owned(),
                })
                .collect();
            url.set_query(Some(&rewritten.join("&")));
        }
        self.text(url.as_str())
    }

    /// A body with the values of secret JSON keys and form fields, and the
    /// known secrets, replaced in place.
    pub fn body(&self, bytes: &[u8]) -> Vec<u8> {
        let Ok(text) = std::str::from_utf8(bytes) else {
            return bytes.to_vec();
        };
        // A number or boolean under a secret key is written `"REDACTED"`
        // first, the shape a masked string has (#3213): read off the tokens,
        // so a body that does not parse is masked the same way.
        let scalars_masked;
        let text = if text.trim_start().starts_with(['{', '[']) {
            scalars_masked = mask_secret_scalars(text);
            scalars_masked.as_str()
        } else {
            text
        };
        let mut values: Vec<String> = Vec::new();
        // `Value`'s parse is the gate: it refuses a body nested past 128
        // levels, so the walk below, one level a call, is bounded too.
        let json = serde_json::from_str::<serde_json::Value>(text).is_ok();
        if json {
            secret_json_values(text, false, &mut values);
        } else if text.trim_start().starts_with(['{', '[']) {
            // A body that looks like JSON and does not parse (a lone
            // surrogate, `\ud800`, under any key; nesting past 128 levels):
            // its secret values are read off its tokens, as written, and
            // masked in its raw text below, so none stays in clear.
            unparsed_secret_values(text, &mut values);
        } else if !text.contains(char::is_whitespace) && text.contains('=') {
            for pair in text.split('&') {
                if let Some((name, value)) = pair.split_once('=')
                    && is_secret_name(&decode(name))
                    && !value.is_empty()
                {
                    values.push(value.to_owned());
                }
            }
        }
        let mut secrets: Vec<&str> = values
            .iter()
            .map(String::as_str)
            .filter(|value| value.len() >= 3 && *value != REDACTED)
            .collect();
        secrets.extend(self.secrets.iter().map(String::as_str));
        // A JSON body is masked string by string, each decoded (#3163): a
        // secret matched in the body's raw text could start inside another
        // string's escape and split it (`"a\\/sec-x"` became `"a\REDACTED"`,
        // which is no JSON). Decoded, every spelling of a value is one text,
        // and a string the masking changes is written back as serde_json
        // escapes it; the others keep their bytes.
        if json {
            return mask_strings(text, &secrets).into_bytes();
        }
        // One pass of the proved kernel (`opentide_core::mask`, #2632) over
        // the values and the known secrets together (#2932): replacing each
        // in turn left `CDEFGH` of `12345678ABCDEFGH` once `12345678AB` was
        // replaced, and a known secret masked after the values could no
        // longer be found where a value had eaten part of it.
        opentide_core::mask::mask_secrets(text, &secrets, REDACTED).into_bytes()
    }
}

/// The JSON text *json* masked one token at a time: each string literal
/// that holds one of *secrets* once decoded is written back masked, as
/// serde_json escapes it, and the text between the strings (numbers, `true`,
/// punctuation) has the *secrets* masked as it is written (a secret value
/// echoed as a number, `"otp":123456`, too); every other byte as it was.
/// *json* is valid JSON (the caller parsed it), so a `"` outside a string
/// opens one and a `\` inside escapes the next byte. A masked string is a
/// string, so the result is JSON unless a secret was masked between the
/// strings (in a number or a literal), which fails closed: the body is no
/// longer JSON, and the secret is not in it.
///
/// shortcut: a secret that runs across a string's quote is not found. A
/// body serde_json cannot parse (a string it cannot decode, such as a lone
/// surrogate `\ud800` under any key, or nesting past 128 levels) never
/// reaches this function: [`Redaction::body`] masks its secret values as
/// written, in its raw text ([`unparsed_secret_values`]).
///
/// Each string and each gap is masked against the secrets found in it
/// ([`Present`]), not against all of them: a secret key holding N strings
/// makes N secrets, and handing every one to each of the N strings cost N²
/// (2,000 strings took 2.7 s, #3163 review).
fn mask_strings(json: &str, secrets: &[&str]) -> String {
    let present = Present::new(secrets);
    let mask = |text: &str| present.mask(text);
    let mut out = String::with_capacity(json.len());
    let bytes = json.as_bytes();
    let mut gap = 0;
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        if byte != b'"' {
            at += 1;
            continue;
        }
        out.push_str(&mask(json.get(gap..at).unwrap_or("")));
        let start = at;
        at += 1;
        while let Some(&byte) = bytes.get(at)
            && byte != b'"'
        {
            at += if byte == b'\\' { 2 } else { 1 };
        }
        at = (at + 1).min(bytes.len());
        let literal = json.get(start..at).unwrap_or("");
        match serde_json::from_str::<String>(literal) {
            Ok(decoded) => {
                let masked = mask(&decoded);
                if masked == decoded {
                    out.push_str(literal);
                } else {
                    out.push_str(
                        &serde_json::to_string(&masked).unwrap_or_else(|_| literal.to_owned()),
                    );
                }
            }
            // Unreachable: *json* parsed, so each of its strings decodes.
            Err(_) => out.push_str(&mask(literal)),
        }
        gap = at;
    }
    out.push_str(&mask(json.get(gap..).unwrap_or("")));
    out
}

/// The secrets of a body, found in one scan of a text ([`aho_corasick`],
/// every occurrence, overlapping ones too), so that a text is masked by the
/// proved kernel (`opentide_core::mask::mask_secrets`) against the secrets
/// it holds rather than against all of them.
///
/// Why the output, like the kernel's over every secret, holds none of the
/// body's secrets (it is not always the same text: the masks can fall
/// elsewhere, in 2 of 600,000 random bodies the #3183 review tried):
/// - A text that holds no secret is the kernel's output as it is (its
///   `!has_occurrence(text) ==> out == text`), so it is kept without a call.
/// - Otherwise the kernel is handed the secrets that occur in the text, and
///   its output is scanned again for every secret: a mask can join its
///   neighbours into a secret the text did not hold (`ok-key-` and a masked
///   `zzz` make `ok-key-RED`). Any secret found there is added and the text
///   masked again from the start, until the output holds no secret that was
///   not handed to the kernel. The kernel leaves no occurrence of one it was
///   handed (unless a secret is made of the mask's bytes alone, as over
///   every secret), so the output holds none of the body's secrets. Each
///   round adds a secret, so it ends.
struct Present<'a> {
    secrets: &'a [&'a str],
    finder: Option<aho_corasick::AhoCorasick>,
}

impl<'a> Present<'a> {
    fn new(secrets: &'a [&'a str]) -> Self {
        let finder = if secrets.is_empty() {
            None
        } else {
            // A build error (a pattern set past the automaton's size limit)
            // falls back to the kernel over every secret.
            // shortcut: that fallback hands every text every secret, the
            // N² work of #3163's review; build with a larger limit
            // (`AhoCorasickBuilder`) if a recording ever reaches it.
            aho_corasick::AhoCorasick::new(secrets).ok()
        };
        Self { secrets, finder }
    }

    /// The indices of the secrets that occur in `text`, each once, ascending.
    fn found(finder: &aho_corasick::AhoCorasick, text: &str) -> Vec<usize> {
        let mut found: Vec<usize> = finder
            .find_overlapping_iter(text)
            .map(|hit| hit.pattern().as_usize())
            .collect();
        found.sort_unstable();
        found.dedup();
        found
    }

    /// `text` masked: what the kernel over every secret leaves no secret in.
    fn mask(&self, text: &str) -> String {
        let Some(finder) = &self.finder else {
            return kernel(text, self.secrets);
        };
        let mut handed = Self::found(finder, text);
        if handed.is_empty() {
            return text.to_owned();
        }
        loop {
            let secrets: Vec<&str> = handed
                .iter()
                .filter_map(|&index| self.secrets.get(index).copied())
                .collect();
            let out = kernel(text, &secrets);
            let before = handed.len();
            handed.extend(Self::found(finder, &out));
            handed.sort_unstable();
            handed.dedup();
            if handed.len() == before {
                return out;
            }
        }
    }
}

/// The proved kernel (`opentide_core::mask::mask_secrets`) with
/// [`REDACTED`]; under test, it counts the secrets it is handed.
fn kernel(text: &str, secrets: &[&str]) -> String {
    #[cfg(test)]
    tests::HANDED.with(|handed| handed.set(handed.get() + secrets.len()));
    opentide_core::mask::mask_secrets(text, secrets, REDACTED)
}

/// The values under secret keys of a body that looks like JSON but does not
/// parse, read off its tokens with no recursion (a stack of flags, one per
/// open `{` or `[`, so any depth): each string after a secret key, or
/// anywhere inside the object or array a secret key holds, as written
/// between its quotes, decoded too when it decodes, and as serde_json
/// escapes that decoded text. A string is a key when a `:` follows it.
///
/// A number or boolean under a secret key is not read here:
/// [`mask_secret_scalars`] has already written it `"REDACTED"`.
///
/// shortcut: an echo in a fourth spelling
/// (neither as written, decoded nor serde_json's escaping: `k\u002f1-sec`
/// for a value written `k\/1-sec`) is not found; the body is not JSON, so
/// its masked text is not either.
fn unparsed_secret_values(text: &str, out: &mut Vec<String>) {
    let bytes = text.as_bytes();
    // Whether each open container is under a secret key.
    let mut open: Vec<bool> = Vec::new();
    // Whether the value after the last key is secret.
    let mut pending: Option<bool> = None;
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        let inside = open.last().copied().unwrap_or(false);
        match byte {
            b'"' => {
                let start = at;
                at += 1;
                while let Some(&byte) = bytes.get(at)
                    && byte != b'"'
                {
                    at += if byte == b'\\' { 2 } else { 1 };
                }
                at = (at + 1).min(bytes.len());
                let literal = text.get(start..at).unwrap_or("");
                let raw = literal
                    .strip_prefix('"')
                    .map(|rest| rest.strip_suffix('"').unwrap_or(rest))
                    .unwrap_or(literal);
                let decoded = serde_json::from_str::<String>(literal).ok();
                let rest = text.get(at..).unwrap_or("");
                if rest.trim_start().starts_with(':') {
                    let name = decoded.as_deref().unwrap_or(raw);
                    pending = Some(inside || is_secret_name(name));
                } else if pending.take().unwrap_or(inside) {
                    out.push(raw.to_owned());
                    if let Some(decoded) = decoded {
                        // serde_json's own escaping of it too, the spelling
                        // trunk's masking collected (`\"q` for `\u0022q`).
                        if let Ok(encoded) = serde_json::to_string(&decoded)
                            && let Some(inner) =
                                encoded.strip_prefix('"').and_then(|e| e.strip_suffix('"'))
                            && inner != raw
                            && inner != decoded
                        {
                            out.push(inner.to_owned());
                        }
                        if decoded != raw {
                            out.push(decoded);
                        }
                    }
                }
                continue;
            }
            b'{' | b'[' => open.push(pending.take().unwrap_or(inside)),
            b'}' | b']' => {
                open.pop();
                pending = None;
            }
            b',' => pending = None,
            _ => {}
        }
        at += 1;
    }
}

/// What an open `{` or `[` is, to [`mask_secret_scalars`].
#[derive(Clone, Copy)]
struct Open {
    /// Under a secret key: every scalar inside is masked.
    secret: bool,
    /// An object that is an error envelope (its `code` number is kept).
    envelope: bool,
    /// An array under an `errors` key (its objects are envelopes).
    errors: bool,
}

/// The names the error-envelope rule of [`mask_secret_scalars`] reads.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Name {
    Code,
    Error,
    Errors,
    Other,
}

/// The key whose value comes next, to [`mask_secret_scalars`].
#[derive(Clone, Copy)]
struct Key {
    /// A secret name, or inside a secret container.
    secret: bool,
    name: Name,
}

impl Key {
    /// The key written as the string *literal* (quotes included), read
    /// decoded when it decodes and as written otherwise; *inside* when its
    /// object is under a secret key.
    fn read(literal: &str, inside: bool) -> Self {
        let decoded = serde_json::from_str::<String>(literal).ok();
        let raw = literal
            .strip_prefix('"')
            .map(|rest| rest.strip_suffix('"').unwrap_or(rest))
            .unwrap_or(literal);
        let name = decoded.as_deref().unwrap_or(raw);
        Self {
            secret: inside || is_secret_name(name),
            name: if name.eq_ignore_ascii_case("code") {
                Name::Code
            } else if name.eq_ignore_ascii_case("error") {
                Name::Error
            } else if name.eq_ignore_ascii_case("errors") {
                Name::Errors
            } else {
                Name::Other
            },
        }
    }
}

/// *text*, a body that looks like JSON (it may not parse), with each number,
/// `true` and `false` under a secret key written as the string
/// `"REDACTED"`, the shape a masked string value has, so a JSON body stays
/// JSON (#3213): the key's own value, and every such value inside the
/// object or array the key holds (`{"pin":1234}`, `{"token":[1,2]}`). `null`
/// names nothing and is kept, and so is every other byte.
///
/// `code` fails closed: a number under it is masked, except in an error
/// envelope, an object that is the value of an `error` key or an element
/// of an `errors` array (CrowdStrike's and SentinelOne's
/// `errors[].code`, Bitdefender's JSON-RPC `error.code`), whose number is
/// the API's error code, which the connectors read. An OAuth authorization
/// code is a string (RFC 6749, 4.1.2) and is masked as before; `true` and
/// `false` under `code` are masked everywhere, and so is everything inside
/// a container under a secret key, an envelope there too.
///
/// The tokens are read as [`unparsed_secret_values`] reads them: no
/// recursion (a stack, one entry per open `{` or `[`), a string is a key
/// when a `:` follows it, and a `\` inside a string escapes the next byte.
fn mask_secret_scalars(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    let mut open: Vec<Open> = Vec::new();
    let mut pending: Option<Key> = None;
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        let top = open.last().copied();
        let inside = top.is_some_and(|open| open.secret);
        match byte {
            b'"' => {
                let start = at;
                at += 1;
                while let Some(&byte) = bytes.get(at)
                    && byte != b'"'
                {
                    at += if byte == b'\\' { 2 } else { 1 };
                }
                at = (at + 1).min(bytes.len());
                let rest = text.get(at..).unwrap_or("");
                if rest.trim_start().starts_with(':') {
                    pending = Some(Key::read(text.get(start..at).unwrap_or(""), inside));
                } else {
                    pending = None;
                }
                continue;
            }
            b'{' | b'[' => {
                let key = pending.take();
                let object = byte == b'{';
                open.push(Open {
                    secret: key.map_or(inside, |key| key.secret),
                    // The value of `error`, or an element of `errors`'s
                    // array (no key: the `{` sits in that array).
                    envelope: object
                        && match key {
                            Some(key) => key.name == Name::Error,
                            None => top.is_some_and(|open| open.errors),
                        },
                    errors: !object && key.is_some_and(|key| key.name == Name::Errors),
                });
            }
            b'}' | b']' => {
                open.pop();
                pending = None;
            }
            b',' => pending = None,
            b':' => {}
            byte if byte.is_ascii_whitespace() => {}
            _ => {
                let start = at;
                while let Some(&byte) = bytes.get(at)
                    && !matches!(byte, b'"' | b'{' | b'}' | b'[' | b']' | b',' | b':')
                    && !byte.is_ascii_whitespace()
                {
                    at += 1;
                }
                let token = text.get(start..at).unwrap_or("");
                let key = pending.take();
                let secret = key.map_or(inside, |key| key.secret);
                let boolean = token == "true" || token == "false";
                // An error envelope's own `code` number, not inside a secret
                // container.
                let error_code = !inside
                    && !boolean
                    && key.is_some_and(|key| key.name == Name::Code)
                    && top.is_some_and(|open| open.envelope);
                if secret && token != "null" && !error_code {
                    out.push_str(text.get(copied..start).unwrap_or(""));
                    out.push('"');
                    out.push_str(REDACTED);
                    out.push('"');
                    copied = at;
                }
                continue;
            }
        }
        at += 1;
    }
    out.push_str(text.get(copied..).unwrap_or(""));
    out
}

/// The string values under secret keys of the JSON text *json*, decoded:
/// [`mask_strings`] masks them in the body's strings as decoded, so every
/// spelling of a value is found (`\/` for `/`, `\u00e9` for `é`, #3116).
/// The caller parses *json* as a `Value` first, which bounds its depth
/// (128), and so this walk's.
///
/// shortcut: a key repeated in one object keeps only its last value (as
/// `serde_json::Value` did); read the object with a map visitor if a
/// recording ever repeats a secret key with another value.
fn secret_json_values(json: &str, secret: bool, out: &mut Vec<String>) {
    use serde_json::value::RawValue;
    let trimmed = json.trim();
    if trimmed.starts_with('"') {
        if secret && let Ok(decoded) = serde_json::from_str::<String>(trimmed) {
            out.push(decoded);
        }
    } else if trimmed.starts_with('[') {
        if let Ok(items) = serde_json::from_str::<Vec<&RawValue>>(trimmed) {
            for item in items {
                secret_json_values(item.get(), secret, out);
            }
        }
    } else if trimmed.starts_with('{')
        && let Ok(map) =
            serde_json::from_str::<std::collections::BTreeMap<String, &RawValue>>(trimmed)
    {
        for (key, item) in map {
            secret_json_values(item.get(), secret || is_secret_name(&key), out);
        }
    }
}

/// A form field name, percent-decoded.
fn decode(name: &str) -> String {
    url::form_urlencoded::parse(format!("{name}=").as_bytes())
        .next()
        .map(|(key, _)| key.into_owned())
        .unwrap_or_else(|| name.to_owned())
}

#[cfg(test)]
mod tests {
    use super::{REDACTED, Redaction};
    use std::cell::Cell;

    /// The secret values `unparsed_secret_values` reads from `text`.
    fn unparsed(text: &str) -> Vec<String> {
        let mut values = Vec::new();
        super::unparsed_secret_values(text, &mut values);
        values
    }

    /// A secret key's scalar value is not read here (it is masked as a
    /// scalar): the comma after it ends the key's hold, so a string that
    /// follows with no key of its own is not taken for its value.
    #[test]
    fn a_comma_ends_a_secret_keys_hold_on_the_next_string() {
        assert_eq!(unparsed(r#"{"token": "s3cret"}"#), ["s3cret"]);
        assert_eq!(unparsed(r#"{"token": 1, "stray"}"#), Vec::<String>::new());
        assert_eq!(unparsed(r#"{"token": 1 "stray"}"#), ["stray"]);
    }

    thread_local! {
        /// How many secrets the kernel was handed, over its calls on this
        /// thread ([`super::kernel`]).
        pub(super) static HANDED: Cell<usize> = const { Cell::new(0) };
    }

    /// The secrets the kernel is handed to mask `body`, and the masked body.
    fn handed_for(body: &str) -> (usize, String) {
        HANDED.with(|handed| handed.set(0));
        let masked = String::from_utf8(Redaction::default().body(body.as_bytes())).unwrap();
        (HANDED.with(Cell::get), masked)
    }

    /// #3163 review: a secret key holding N strings makes N secrets; each
    /// string was masked against all of them, N² work (2,000 strings took
    /// 2.7 s, 20,000 over five minutes, where trunk took 25 ms). Each string
    /// is now handed the secrets it holds: the work grows as N, and every
    /// string is still masked.
    #[test]
    fn a_secret_key_holding_many_strings_is_masked_in_linear_work() {
        let body = |n: usize| {
            let items: Vec<String> = (0..n).map(|i| format!("\"v{i:06}-sec\"")).collect();
            format!(
                "{{\"tokens\":[{}],\"echo\":\"v000001-sec\"}}",
                items.join(",")
            )
        };
        let (small, masked) = handed_for(&body(1_000));
        assert!(!masked.contains("-sec"), "{masked}");
        let (large, masked) = handed_for(&body(2_000));
        assert!(!masked.contains("-sec"), "a value stays in clear");
        assert!(
            small <= 4 * 1_000,
            "{small} secrets handed for 1,000 strings"
        );
        assert!(
            large <= 2 * small + 8,
            "{small} for 1,000 strings, {large} for 2,000"
        );
    }

    /// A mask that joins its neighbours into a secret the text did not hold
    /// (`ok-key-` and a masked `zzz` make `ok-key-RED`) is masked too, inside
    /// a JSON string, where each string is handed only the secrets it holds.
    #[test]
    fn a_secret_a_mask_forms_inside_a_string_is_masked() {
        let redaction = Redaction::new(["ok-key-RED".to_owned(), "zzz".to_owned()]);
        let masked =
            String::from_utf8(redaction.body(br#"{"note":"ok-key-zzz","n":"ok-key-"}"#)).unwrap();
        assert!(!masked.contains("ok-key-RED"), "{masked}");
        assert!(!masked.contains("zzz"), "{masked}");
        assert!(masked.contains(r#""n":"ok-key-""#), "{masked}");
    }

    #[test]
    fn a_mask_never_re_forms_a_secret() {
        // `zzz` masked as `REDACTED` after `ok-key-` made `ok-key-RED`, a
        // secret, which the one pass the cassettes ran left in clear.
        let redaction = Redaction::new(["ok-key-RED".to_owned(), "zzz".to_owned()]);
        let text = redaction.text("ok-key-zzz");
        assert!(!text.contains("ok-key-RED"), "{text}");
    }

    #[test]
    fn secrets_that_overlap_are_replaced_whole() {
        // Longest first, the sequential replace left `CDEFGH` of the second
        // in clear once the first was replaced (#2632).
        let redaction = Redaction::new(["12345678AB".to_owned(), "ABCDEFGH".to_owned()]);
        assert_eq!(redaction.text("12345678ABCDEFGH"), REDACTED);
        assert_eq!(
            redaction.text("a 12345678AB b ABCDEFGH c"),
            format!("a {REDACTED} b {REDACTED} c")
        );
    }

    #[test]
    fn a_secret_apart_from_the_others_is_replaced_where_it_is() {
        let redaction = Redaction::new(["hunter2".to_owned()]);
        assert_eq!(
            redaction.text("pw=hunter2&x=1"),
            format!("pw={REDACTED}&x=1")
        );
        assert_eq!(redaction.text("nothing"), "nothing");
    }

    /// #2932: the values of secret keys that overlap in the body, and a value
    /// that overlaps a known secret, are masked whole, in one pass.
    #[test]
    fn body_values_that_overlap_are_replaced_whole() {
        let none = Redaction::default();
        let body = br#"{"token":"12345678AB","password":"ABCDEFGH","echo":"12345678ABCDEFGH"}"#;
        let masked = String::from_utf8(none.body(body)).unwrap();
        assert_eq!(
            masked,
            format!(r#"{{"token":"{REDACTED}","password":"{REDACTED}","echo":"{REDACTED}"}}"#)
        );
        // A form's value, and a known secret it overlaps.
        let known = Redaction::new(["ABCDEFGH".to_owned()]);
        let masked =
            String::from_utf8(known.body(b"api_key=12345678AB&q=12345678ABCDEFGH")).unwrap();
        assert_eq!(masked, format!("api_key={REDACTED}&q={REDACTED}"));
        // The rest of the body's bytes stay as they were.
        let masked = String::from_utf8(none.body(br#"{ "token" : "abcdef", "n": 1 }"#)).unwrap();
        assert_eq!(masked, format!(r#"{{ "token" : "{REDACTED}", "n": 1 }}"#));
    }

    /// #3163: a secret's spelling inside another string, right after that
    /// string's escaped backslash, is not matched across the escape: the
    /// body stays JSON, and each secret is masked where it decodes.
    #[test]
    fn masking_never_splits_another_strings_escape() {
        let none = Redaction::default();
        let cases: [(&[u8], &str); 3] = [
            (
                br#"{"token":"\/sec-x","x":"a\\/sec-x"}"#,
                r#"{"token":"REDACTED","x":"a\\REDACTED"}"#,
            ),
            (
                br#"{"token":"\u00e9-sec1","x":"a\\u00e9-sec1"}"#,
                r#"{"token":"REDACTED","x":"a\\u00e9-sec1"}"#,
            ),
            (
                br#"{"token":"nsec1","x":"a\nsec1","y":"nsec1"}"#,
                r#"{"token":"REDACTED","x":"a\nsec1","y":"REDACTED"}"#,
            ),
        ];
        for (body, expected) in cases {
            let masked = String::from_utf8(none.body(body)).unwrap();
            assert_eq!(masked, expected);
            assert!(
                serde_json::from_str::<serde_json::Value>(&masked).is_ok(),
                "{masked}"
            );
        }
        // A known secret in a number, outside every string, is masked too.
        let known = Redaction::new(["1234567".to_owned()]);
        let masked = String::from_utf8(known.body(br#"{"n":91234567,"s":"x1234567"}"#)).unwrap();
        assert_eq!(masked, r#"{"n":9REDACTED,"s":"xREDACTED"}"#);
    }

    /// A body nested 10 000 levels deep (a hostile server's answer through
    /// the recording proxy) has its secret value masked with no stack
    /// overflow: `Value` refuses it past 128 levels, and the tokens of a body
    /// that does not parse are read with no recursion. Only the value
    /// changes.
    #[test]
    fn a_body_nested_too_deep_has_its_secret_masked_without_a_stack_overflow() {
        let body = format!(
            "{}{}",
            "{\"token\":".repeat(10_000),
            "\"s3cret\"".to_owned() + &"}".repeat(10_000)
        );
        let masked = Redaction::default().body(body.as_bytes());
        let expected = format!(
            "{}\"{REDACTED}\"{}",
            "{\"token\":".repeat(10_000),
            "}".repeat(10_000)
        );
        assert_eq!(masked, expected.as_bytes(), "only the value is masked");
        let body = format!("{}1{}", "[".repeat(10_000), "]".repeat(10_000));
        assert_eq!(Redaction::default().body(body.as_bytes()), body.as_bytes());
    }

    /// #3163 review: a secret value echoed outside a string, as a number
    /// (`"otp":123456` after `"code":"123456"`), is masked as it was before
    /// the body was masked string by string: no digit of it is recorded.
    /// The body is then no longer JSON; it fails closed.
    #[test]
    fn a_secret_value_echoed_as_a_number_is_masked() {
        let none = Redaction::default();
        let cases: [(&[u8], &str); 2] = [
            (br#"{"token":"12345","n":12345,"s":"12345"}"#, "12345"),
            (br#"{"code":"123456","otp":123456}"#, "123456"),
        ];
        for (body, value) in cases {
            let masked = String::from_utf8(none.body(body)).unwrap();
            assert!(!masked.contains(value), "{value} in {masked}");
        }
    }

    /// #3163 review: a body serde_json cannot parse, a lone surrogate
    /// (`\ud800`) under any key, has its secret values masked as written,
    /// a secret key's whole object too; before, every one stayed in clear.
    #[test]
    fn a_body_that_does_not_parse_has_its_secret_values_masked() {
        let none = Redaction::default();
        let cases: [(&[u8], &[&str]); 3] = [
            (br#"{"token":"lone-sec","note":"\ud800"}"#, &["lone-sec"]),
            (
                br#"{"token":{"nested":"deep-sec","list":["l-sec"]},"e":"deep-sec","x":"\ud800"}"#,
                &["deep-sec", "l-sec"],
            ),
            (
                br#"[{"api_key":"k\/1-sec"},"k\/1-sec","k/1-sec","\udfff"]"#,
                &["1-sec"],
            ),
        ];
        for (body, values) in cases {
            assert!(serde_json::from_slice::<serde_json::Value>(body).is_err());
            let masked = String::from_utf8(none.body(body)).unwrap();
            for value in values {
                assert!(!masked.contains(value), "{value} in {masked}");
            }
            assert!(masked.contains(REDACTED), "{masked}");
        }
        // A non-secret key's value is kept.
        let masked = String::from_utf8(none.body(br#"{"note":"keep-me","x":"\ud800"}"#)).unwrap();
        assert!(masked.contains("keep-me"), "{masked}");
        // #3163 review: an echo in serde_json's escaping of the value
        // (`\n` for a value written `\u000a`), as trunk collected it.
        let masked = String::from_utf8(
            none.body(br#"{"token":"a\u000ab-sec","e":"a\nb-sec","x":"\ud800"}"#),
        )
        .unwrap();
        assert!(!masked.contains(r"a\nb-sec"), "{masked}");
    }

    /// #3213: a number or boolean under a secret key (its own value, or
    /// inside the object or array it holds) is written `"REDACTED"`, the
    /// shape a masked string has, so the body stays JSON; `null` and the
    /// values of other keys are kept (`code`: the next test).
    #[test]
    fn a_number_under_a_secret_key_is_masked() {
        let none = Redaction::default();
        let cases: [(&[u8], &str); 6] = [
            (br#"{"pin":123456}"#, r#"{"pin":"REDACTED"}"#),
            (
                br#"{"auth":{"otp":42,"n":7}}"#,
                r#"{"auth":{"otp":"REDACTED","n":7}}"#,
            ),
            (
                br#"{"token":[1, 2.5e3, -3]}"#,
                r#"{"token":["REDACTED", "REDACTED", "REDACTED"]}"#,
            ),
            (
                br#"{"api_key": true, "session":null, "x": 1}"#,
                r#"{"api_key": "REDACTED", "session":null, "x": 1}"#,
            ),
            (
                br#"{"secret":{"a":{"b":[9]}},"c":[9]}"#,
                r#"{"secret":{"a":{"b":["REDACTED"]}},"c":[9]}"#,
            ),
            (
                br#"{"errors":[{"code":404,"message":"m"}],"code":true}"#,
                r#"{"errors":[{"code":404,"message":"m"}],"code":"REDACTED"}"#,
            ),
        ];
        for (body, expected) in cases {
            let masked = String::from_utf8(none.body(body)).unwrap();
            assert_eq!(masked, expected);
            assert!(
                serde_json::from_str::<serde_json::Value>(&masked).is_ok(),
                "{masked}"
            );
        }
        // A body that does not parse (a lone surrogate): masked the same way.
        let body = br#"{"pin":987654,"auth":{"otp":[42]},"note":"\ud800"}"#;
        assert!(serde_json::from_slice::<serde_json::Value>(body).is_err());
        let masked = String::from_utf8(none.body(body)).unwrap();
        assert_eq!(
            masked,
            r#"{"pin":"REDACTED","auth":{"otp":["REDACTED"]},"note":"\ud800"}"#
        );
    }

    /// #3213, `code` fails closed: a number under `code` is masked, except
    /// in an error envelope (the value of `error`, an element of `errors`),
    /// where it is the API's error code; not in one under a secret key
    /// either. The same rule for a body that does not parse.
    #[test]
    fn a_code_number_is_masked_outside_an_error_envelope() {
        let none = Redaction::default();
        let cases: [(&str, &str); 7] = [
            (r#"{"code":123456}"#, r#"{"code":"REDACTED"}"#),
            (r#"{"data":{"code":42}}"#, r#"{"data":{"code":"REDACTED"}}"#),
            (
                r#"{"errors":[{"code":403}]}"#,
                r#"{"errors":[{"code":403}]}"#,
            ),
            (
                r#"{"error":{"code":-32602,"message":"m"}}"#,
                r#"{"error":{"code":-32602,"message":"m"}}"#,
            ),
            (
                r#"{"errors":[{"code":true},[{"code":1}]]}"#,
                r#"{"errors":[{"code":"REDACTED"},[{"code":"REDACTED"}]]}"#,
            ),
            (
                r#"{"error":{"details":{"code":7}},"errors":{"code":8}}"#,
                r#"{"error":{"details":{"code":"REDACTED"}},"errors":{"code":"REDACTED"}}"#,
            ),
            (
                r#"{"token":{"error":{"code":5}}}"#,
                r#"{"token":{"error":{"code":"REDACTED"}}}"#,
            ),
        ];
        for (body, expected) in cases {
            let masked = String::from_utf8(none.body(body.as_bytes())).unwrap();
            assert_eq!(masked, expected, "{body}");
            // A lone surrogate after it: the body no longer parses.
            let unparsed = format!(r#"[{body},"\ud800"]"#);
            assert!(serde_json::from_str::<serde_json::Value>(&unparsed).is_err());
            let masked = String::from_utf8(none.body(unparsed.as_bytes())).unwrap();
            assert_eq!(masked, format!(r#"[{expected},"\ud800"]"#), "{unparsed}");
        }
    }

    /// #3116: a secret value is masked as the body spells it, whatever escapes
    /// its writer chose (`\/` for a `/`, `\u00e9` for an ASCII-only writer's
    /// `é`, any `\uXXXX` of an ASCII character).
    #[test]
    fn body_values_are_masked_as_the_body_escapes_them() {
        let none = Redaction::default();
        let cases: [(&[u8], &str); 4] = [
            (br#"{"token":"ab\/cd\/ef"}"#, "cd"),
            (br#"{"token":"caf\u00e9-secret-1"}"#, "secret"),
            (br#"{"token":"\u0041BCDEFGH"}"#, "BCDEFGH"),
            (
                br#"{"auth":{"password":"p\u00e4ss\/w0rd"},"echo":"p\u00e4ss\/w0rd"}"#,
                "w0rd",
            ),
        ];
        for (body, part) in cases {
            let masked = String::from_utf8(none.body(body)).unwrap();
            assert!(!masked.contains(part), "{part} in {masked}");
            assert!(masked.contains(REDACTED), "{masked}");
        }
    }

    /// Only a body that is one form (no whitespace, a `=`) has its secret
    /// fields masked, and only the secret fields: any other text, and a
    /// form's other fields, stay as they are.
    #[test]
    fn a_form_body_is_masked_only_where_a_secret_field_has_a_value() {
        let none = Redaction::default();
        let masked = |body: &str| String::from_utf8(none.body(body.as_bytes())).unwrap();
        // Not a form: prose that holds a `=`.
        assert_eq!(
            masked("the password=hunter2xyz is shown"),
            "the password=hunter2xyz is shown"
        );
        // Not a form: nothing to split, with a value shaped like a secret.
        assert_eq!(masked("hunter2xyz"), "hunter2xyz");
        // A field that is not secret keeps its value, a secret field's is masked.
        assert_eq!(
            masked("user=alice&password=hunter2xyz"),
            format!("user=alice&password={REDACTED}")
        );
        // A secret field with no value masks nothing.
        assert_eq!(masked("password=&user=alice"), "password=&user=alice");
    }

    /// A secret field's value of under three characters is no secret worth a
    /// mask (it would hit every `ab` of the body): it stays, and so do the
    /// same characters elsewhere.
    #[test]
    fn a_form_value_under_three_characters_is_not_masked() {
        let none = Redaction::default();
        let masked = String::from_utf8(none.body(b"password=ab&note=ab-cd")).unwrap();
        assert_eq!(masked, "password=ab&note=ab-cd");
        let masked = String::from_utf8(none.body(b"password=abc&note=abc-cd")).unwrap();
        assert_eq!(masked, format!("password={REDACTED}&note={REDACTED}-cd"));
    }
}
