//! A credential variable set to nothing, or to blanks, is unset.
//!
//! Sent as the credential, an empty token is only refused by the tenant (a
//! `401`), and a report would say "credentials refused" for what is a variable
//! nobody set. Every platform's `$NAME` setup value is resolved by the one
//! helper (`credentials::resolve`, through `Tenant::from_setup`), so each
//! platform's tenant shape is checked here.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_connectors::credentials::Mode;
use opentide_connectors::tenant::unset_variables;
use opentide_connectors::{ConnectorError, Environment, HttpSettings, Tenant};

/// One tenant's `setup` table, as a workspace's platform file writes it.
fn setup(text: &str) -> opentide_core::json::Object {
    toml::from_str(text).unwrap()
}

#[test]
fn a_blank_credential_is_the_unset_variable_on_every_platform_it_is_read_for() {
    let platforms = [
        (
            "graylog",
            "url = \"http://127.0.0.1:9000\"\ntoken = \"$GRAYLOG_TOKEN\"\n",
            "GRAYLOG_TOKEN",
        ),
        (
            "sentinel_one",
            "url = \"https://example.invalid\"\ntoken = \"$S1_TOKEN\"\n",
            "S1_TOKEN",
        ),
    ];
    for (platform, text, variable) in platforms {
        let setup = setup(text);
        for blank in ["", "   "] {
            let env = Environment::from_pairs([(variable, blank)]);
            let error = Tenant::from_setup(
                platform,
                "prod",
                &setup,
                &env,
                Mode::Required,
                &HttpSettings::default(),
            )
            .unwrap_err();
            assert!(
                matches!(&error, ConnectorError::MissingCredential { variable: named, .. } if named == variable),
                "{platform} {blank:?}: {error:?}"
            );
            assert_eq!(unset_variables(&setup, &env), [variable], "{platform}");
        }
        // A value is still a value.
        let env = Environment::from_pairs([(variable, "t0ken")]);
        let tenant = Tenant::from_setup(
            platform,
            "prod",
            &setup,
            &env,
            Mode::Required,
            &HttpSettings::default(),
        )
        .unwrap();
        assert_eq!(tenant.secret("token").unwrap().expose(), "t0ken");
        assert!(unset_variables(&setup, &env).is_empty());
    }
}
