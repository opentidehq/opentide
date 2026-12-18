//! Catalogues read from a tenant into the workspace, under
//! `.opentide/catalogs/` (#3452): data the user's own tenants serve, kept
//! beside the detections so that validation, the editor and the SDKs can
//! read it without a connection. Not the catalogues bundled with opentide
//! (`data/catalogs/`), nor the object catalogue ([`crate::catalogue`]).

pub mod falco;
pub mod splunk;
pub mod sysdig;
