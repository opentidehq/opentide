//! A name or an id written into a request's path, for one tenant: the
//! proved encoder (`opentide_compile::path::seg`), its refusal of a name no
//! segment can carry a refusal of the rule's request.

use opentide_compile::path::{self, Segment};

use crate::error::ConnectorError;
use crate::tenant::TenantLabel;

/// `text` as one segment of a request's path for the tenant `label`
/// names ([`path::seg`]): percent-encoded, so it holds no `/`, `?`, `#`
/// or `\`.
///
/// # Errors
///
/// `text` is empty, `.` or `..`, which would ask for another path (the
/// collection above it, the path itself or its parent): the request is
/// refused, as one the tenant refused, and is never sent.
pub(crate) fn seg(label: &TenantLabel, text: &str) -> Result<Segment, ConnectorError> {
    path::seg(text).map_err(|error| ConnectorError::Refused {
        platform: label.platform.clone(),
        tenant: label.tenant.clone(),
        message: error.to_string(),
        detail: None,
        // Never sent: the tenant answered nothing.
        status: None,
    })
}
