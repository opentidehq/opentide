//! #2832: no `Debug` of a type that holds a proxy URL or a credential prints
//! it. Each test fails on the derived `Debug` it replaced.

use clap::Parser;

use crate::redact::Redactor;

const PASSWORD: &str = "s3cr3t-Tok3n-ZZ91";
const USER: &str = "svc-proxy-user";

fn proxy() -> String {
    format!("http://{USER}:{PASSWORD}@proxy.corp:3128")
}

fn assert_clean(what: &str, text: &str) {
    for leak in [PASSWORD, USER] {
        assert!(!text.contains(leak), "{what} printed {leak}: {text}");
    }
}

/// `text` names `what` and shows the proxy as `scheme://host:port`: a `Debug`
/// that prints nothing would be clean too.
fn assert_shows_the_proxy(what: &str, text: &str) {
    assert!(text.contains(what), "{what} is not named: {text}");
    assert!(
        text.contains("http://proxy.corp:3128"),
        "{what} does not show the proxy: {text}"
    );
}

fn both(value: &impl std::fmt::Debug) -> String {
    format!("{value:?} {value:#?}")
}

#[test]
fn globals_print_the_proxy_without_its_credentials() {
    let globals = crate::app::Globals {
        proxy: Some(proxy()),
        ..Default::default()
    };
    let text = both(&globals);
    assert_clean("Globals", &text);
    assert!(text.contains("http://proxy.corp:3128"), "{text}");
}

#[test]
fn the_root_options_print_the_proxy_without_its_credentials() {
    let cli = crate::tree::Cli::try_parse_from(["opentide", "--proxy", &proxy(), "doctor"])
        .expect("parses");
    let text = both(&cli);
    assert_clean("Cli", &text);
    assert_shows_the_proxy("Cli", &text);
    assert!(text.contains("command"), "{text}");
}

#[test]
fn both_launches_print_the_proxy_without_its_credentials() {
    let serve = crate::serve::Launch {
        proxy: Some(proxy()),
        ..Default::default()
    };
    let text = both(&serve);
    assert_clean("serve::Launch", &text);
    assert_shows_the_proxy("Launch", &text);
    let mcp = crate::mcp::Launch {
        proxy: Some(proxy()),
        ..Default::default()
    };
    let text = both(&mcp);
    assert_clean("mcp::Launch", &text);
    assert_shows_the_proxy("Launch", &text);
}

#[test]
fn a_value_that_is_no_proxy_url_prints_as_stars() {
    let globals = crate::app::Globals {
        proxy: Some(format!("http://host/x:{PASSWORD}@evil")),
        ..Default::default()
    };
    let text = both(&globals);
    assert_clean("Globals", &text);
    assert!(text.contains("***"), "{text}");
}

#[test]
fn the_validate_context_prints_the_proxy_without_its_credentials() {
    use crate::commands::{Terminal, validate::Context};
    let env = crate::env::Env::from_pairs(Vec::<(String, String)>::new());
    let terminal = Terminal::plain(crate::mode::Mode::Plain);
    let proxy = proxy();
    let cx = Context {
        repo: None,
        env: &env,
        cwd: std::path::Path::new("."),
        version: "0",
        terminal: &terminal,
        proxy: Some(&proxy),
    };
    let text = both(&cx);
    assert_clean("validate::Context", &text);
    assert_shows_the_proxy("Context", &text);
}

#[test]
fn a_redactor_prints_how_many_secrets_it_masks_not_the_secrets() {
    let redactor = Redactor::new(vec![PASSWORD.to_owned()], vec!["prod-tenant".to_owned()]);
    let text = both(&redactor);
    assert_clean("Redactor", &text);
    assert!(text.contains("1 masked"), "{text}");
    assert!(
        !text.contains("prod-tenant"),
        "printed an identifier: {text}"
    );
}
