//! A loopback stand-in whose port stays held once its listener closes.
//!
//! A test tenant that answers some requests and then "goes away" drops its
//! listener and expects the next connection to be refused. Dropped alone,
//! the port is free again, and another test running alongside (nextest runs
//! each test in its own process) can bind it and answer. [`listener`] binds
//! the port twice with `SO_REUSEPORT`: the listener, and a socket that never
//! listens. Once the listener closes, nothing listens on the port, so a
//! connection is refused, and the held socket keeps every other socket off
//! it: neither std's nor tokio's listeners set `SO_REUSEPORT`.
//!
//! Linux only. On macOS a second socket bound to the port makes a connection
//! refused while the listener is still open (#4123), and Windows has no
//! `SO_REUSEPORT`. There the port is not held and the race this closes
//! remains.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::net::{SocketAddr, TcpListener};

/// The socket that holds a stand-in's port; the port is free again when it
/// drops, so a test keeps it until its last connection.
pub struct Held(
    #[expect(dead_code, reason = "held only to keep the port bound")] Option<socket2::Socket>,
);

/// A listener on a loopback port, and the [`Held`] socket that keeps the
/// port bound once the listener closes.
pub fn listener() -> (TcpListener, Held) {
    let any: SocketAddr = "127.0.0.1:0".parse().unwrap();
    let listening = socket();
    listening.bind(&any.into()).unwrap();
    listening.listen(128).unwrap();
    let address = listening.local_addr().unwrap();
    let held = if cfg!(target_os = "linux") {
        let held = socket();
        held.bind(&address).unwrap();
        Some(held)
    } else {
        None
    };
    (listening.into(), Held(held))
}

/// A TCP socket that shares its port with the stand-in's other one.
fn socket() -> socket2::Socket {
    let socket = socket2::Socket::new(socket2::Domain::IPV4, socket2::Type::STREAM, None).unwrap();
    #[cfg(target_os = "linux")]
    socket.set_reuse_port(true).unwrap();
    socket
}
