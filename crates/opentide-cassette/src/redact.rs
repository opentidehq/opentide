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
fn mask_strings(json: &str, secrets: &[&str]) -> String {
    let mask = |text: &str| opentide_core::mask::mask_secrets(text, secrets, REDACTED);
    let mut out = String::with_capacity(json.len());
    let bytes = json.as_bytes();
    let mut gap = 0;
    let mut at = 0;
    while at < bytes.len() {
        if bytes.get(at) != Some(&b'"') {
            at += 1;
            continue;
        }
        out.push_str(&mask(json.get(gap..at).unwrap_or("")));
        let start = at;
        at += 1;
        while at < bytes.len() && bytes.get(at) != Some(&b'"') {
            at += if bytes.get(at) == Some(&b'\\') { 2 } else { 1 };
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

/// The values under secret keys of a body that looks like JSON but does not
/// parse, read off its tokens with no recursion (a stack of flags, one per
/// open `{` or `[`, so any depth): each string after a secret key, or
/// anywhere inside the object or array a secret key holds, as written
/// between its quotes, and decoded too when it decodes. A string is a key
/// when a `:` follows it.
///
/// shortcut: only a value written as a string is read (a secret written as
/// a number in such a body stays in clear); the body is not JSON, so its
/// masked text is not either.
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
                while at < bytes.len() && bytes.get(at) != Some(&b'"') {
                    at += if bytes.get(at) == Some(&b'\\') { 2 } else { 1 };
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
                    out.extend(decoded.filter(|value| value != raw));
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
}
