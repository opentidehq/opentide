//! `redact`: the command line's `Redactor` and the cassette's `Redaction`
//! on text with planted secrets. No byte of a secret reaches the output.

use arbitrary::Unstructured;
use opentide_cassette::redact::{REDACTED as CASSETTE_MASK, Redaction};
use opentide_cli::redact::{REDACTED as CLI_MASK, Redactor};

use crate::input::rest;
use crate::oracles;

/// The target: `\0`-separated fields; the first two are secrets, the others
/// pieces of a text, each followed by a secret in a way the first byte of the
/// piece's length picks: bare, quoted, as Rust's `{:?}` writes it, in a URL's
/// user info, in an `Authorization` header, in an assignment, in JSON, in a
/// form body.
pub fn target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let data = rest(u);
    let mut fields = data
        .split(|b| *b == 0)
        .map(|field| String::from_utf8_lossy(field).into_owned());
    let secrets = [
        fields.next().unwrap_or_default(),
        fields.next().unwrap_or_default(),
    ];
    let pieces: Vec<String> = fields.take(12).collect();
    let (text, planted) = plant(&secrets, &pieces);
    cli(&secrets, &text);
    cassette(&secrets, &text, &pieces);
    // The planted secrets are in the text; drop none from the oracle's list
    // that the redactor ignores by rule (see each).
    drop(planted);
    Ok(())
}

/// The text: each piece, then a secret in the style its length picks.
fn plant(secrets: &[String; 2], pieces: &[String]) -> (String, Vec<String>) {
    let mut text = String::new();
    for (index, piece) in pieces.iter().enumerate() {
        let secret = &secrets[index % 2];
        text.push_str(piece);
        match piece.len() % 8 {
            0 => text.push_str(secret),
            1 => text.push_str(&format!("\"{secret}\"")),
            2 => text.push_str(&format!("{secret:?}")),
            3 => text.push_str(&format!("https://user:{secret}@host.example/path?x=1")),
            4 => text.push_str(&format!("Authorization: Bearer {secret}")),
            5 => text.push_str(&format!("password={secret}")),
            6 => text.push_str(&format!("{{\"token\":\"{secret}\"}}")),
            _ => text.push_str(&format!("api_key={secret}&x=1")),
        }
        text.push('\n');
    }
    for secret in secrets {
        text.push_str(&format!("{secret}\n"));
    }
    (text, secrets.to_vec())
}

/// What the oracle may hold the output to: a secret the mask itself holds
/// (`***` and the `*` and `"` in it) shows up in any output.
fn checkable<'a>(secrets: &'a [&'a str], mask: &str) -> Vec<&'a str> {
    secrets
        .iter()
        .copied()
        .filter(|secret| !mask.contains(secret) && !secret.is_empty())
        .collect()
}

fn cli(secrets: &[String; 2], text: &str) {
    let redactor = Redactor::new(secrets.iter().cloned(), Vec::new());
    // `Redactor::new` keeps the secrets it means to hide (trimmed; not a
    // number of fewer than 8 digits, a boolean, a short word): those it
    // kept are the planted ones.
    let kept: Vec<&str> = redactor.secrets.iter().map(String::as_str).collect();
    let kept = checkable(&kept, CLI_MASK);
    let out = redactor.redact(text);
    oracles::no_secret(&kept, &out);
    // One argument holds the whole text: a line split would cut a secret
    // that holds a newline in two, and no redactor can see that.
    let args = [text.to_owned(), format!("--password={text}")];
    let argv = redactor.argv(&args).join("\n");
    oracles::no_secret(&kept, &argv);
}

fn cassette(secrets: &[String; 2], text: &str, pieces: &[String]) {
    let redaction = Redaction::new(secrets.iter().cloned());
    // The cassette keeps a secret of 3 bytes or more; `no_secret` ignores
    // fewer than 4.
    let kept: Vec<&str> = secrets
        .iter()
        .map(String::as_str)
        .filter(|secret| secret.len() >= 3)
        .collect();
    let kept = checkable(&kept, CASSETTE_MASK);
    oracles::no_secret(&kept, &redaction.text(text));
    oracles::no_secret(&kept, &redaction.url(text.lines().next().unwrap_or_default()));
    for piece in pieces {
        oracles::no_secret(&kept, &redaction.header(piece, text));
        oracles::no_secret(&kept, &redaction.url(&format!("https://h/p?{piece}={text}")));
    }
    let body = redaction.body(text.as_bytes());
    oracles::no_secret(&kept, &String::from_utf8_lossy(&body));
    let json = serde_json::json!({"k": text, "token": text}).to_string();
    let body = redaction.body(json.as_bytes());
    oracles::no_secret(&kept, &String::from_utf8_lossy(&body));
}
