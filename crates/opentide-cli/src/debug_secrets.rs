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
    assert_clean("Cli", &both(&cli));
}

#[test]
fn both_launches_print_the_proxy_without_its_credentials() {
    let serve = crate::serve::Launch {
        proxy: Some(proxy()),
        ..Default::default()
    };
    assert_clean("serve::Launch", &both(&serve));
    let mcp = crate::mcp::Launch {
        proxy: Some(proxy()),
        ..Default::default()
    };
    assert_clean("mcp::Launch", &both(&mcp));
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
    assert_clean("validate::Context", &both(&cx));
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
