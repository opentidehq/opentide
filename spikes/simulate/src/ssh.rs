//! The connection. It uses the OpenSSH client of the runner, as RFC 0052 section 3 says.
//! What can be sent depends on the permit: `Attack` and `Cleanup` come from the proved gate only.
use crate::config::{Machine, secret};
use crate::contracts::{Attack, Cleanup};
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub struct Sent {
    pub code: Option<i32>,
    pub out: String,
    pub err: String,
    pub cut: bool,
}
impl Sent {
    pub fn ok(&self) -> bool {
        self.code == Some(0)
    }
}
#[derive(Clone)]
pub struct Host {
    pub machine: Machine,
    known: std::path::PathBuf,
    control: std::path::PathBuf,
    /// How a command reaches the shell: `stdin`, or `arg` to show what that does to the logs.
    pub wrapper: String,
}
pub fn now() -> f64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs_f64()
}
impl Host {
    pub fn new(machine: &Machine, wrapper: &str) -> Self {
        assert!(
            !machine.host.starts_with('-') && !machine.user.starts_with('-'),
            "a host or user that starts with -"
        );
        let dir = std::env::temp_dir().join(format!("sim-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let known = dir.join(format!("{}.known", machine.name));
        std::fs::write(&known, format!("{} {}\n", machine.host, machine.host_key)).unwrap();
        Self {
            machine: machine.clone(),
            known,
            control: dir.join(format!("{}.ctl", machine.name)),
            wrapper: wrapper.into(),
        }
    }
    fn ssh(&self) -> Command {
        let mut c = Command::new("ssh");
        c.args(["-F", "none", "-i", &secret(&self.machine.key)]);
        for o in [
            "BatchMode=yes",
            "IdentitiesOnly=yes",
            "StrictHostKeyChecking=yes",
            "ForwardAgent=no",
            "ClearAllForwardings=yes",
            "SendEnv=-*",
            "ConnectTimeout=15",
            "ServerAliveInterval=5",
            "ServerAliveCountMax=3",
            "ControlMaster=auto",
            "ControlPersist=60",
        ] {
            c.args(["-o", o]);
        }
        c.arg("-o")
            .arg(format!("UserKnownHostsFile={}", self.known.display()));
        c.arg("-o")
            .arg(format!("ControlPath={}", self.control.display()));
        if let Some(connect) = &self.machine.connect {
            c.arg("-o").arg(format!("ProxyCommand={connect}"));
        }
        c.arg("-T")
            .arg(format!("{}@{}", self.machine.user, self.machine.host));
        c
    }
    fn run(&self, remote: &str, stdin: &str, timeout: Duration) -> Sent {
        let mut child = self
            .ssh()
            .arg(remote)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let _ = child.stdin.take().unwrap().write_all(stdin.as_bytes());
        let (mut o, mut e) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
        let read = |mut r: Box<dyn std::io::Read + Send>| {
            std::thread::spawn(move || {
                let mut b = Vec::new();
                let _ = r.read_to_end(&mut b);
                String::from_utf8_lossy(&b).into_owned()
            })
        };
        let _ = (&mut o, &mut e);
        let (o, e) = (read(Box::new(o)), read(Box::new(e)));
        let start = Instant::now();
        let (code, cut) = loop {
            if let Some(s) = child.try_wait().unwrap() {
                break (s.code(), s.code() == Some(255));
            }
            if start.elapsed() > timeout {
                let _ = child.kill();
                let _ = child.wait();
                break (None, true);
            }
            std::thread::sleep(Duration::from_millis(30));
        };
        if cut {
            return Sent {
                code,
                out: String::new(),
                err: if code.is_none() {
                    "timed out".into()
                } else {
                    e.join().unwrap()
                },
                cut,
            };
        }
        Sent {
            code,
            out: o.join().unwrap(),
            err: e.join().unwrap(),
            cut,
        }
    }
    /// Only text that is built into opentide.
    pub fn probe(&self, script: &str) -> Sent {
        self.run("bash -s", script, Duration::from_secs(30))
    }
    fn wrapped(&self, folder: &str, command: &str, timeout: Duration) -> Sent {
        if self.wrapper == "arg" {
            return self.run(
                &format!("cd {folder} && bash -c {}", quote(command)),
                "",
                timeout,
            );
        }
        // The session id goes into the folder first, so that everything the command started can be ended.
        self.run(
            "setsid -w bash -s",
            &format!("cd {folder} || exit 97\necho $$ > pid\n{{ {command}\n}} </dev/null\n"),
            timeout,
        )
    }
    pub fn attack(&self, _permit: &Attack, folder: &str, command: &str, timeout: Duration) -> Sent {
        self.wrapped(folder, command, timeout)
    }
    pub fn clean(&self, _permit: &Cleanup, folder: &str, command: &str, timeout: Duration) -> Sent {
        self.wrapped(folder, command, timeout)
    }
    /// Ends what the last command left running. `true` only when nothing of its session is left.
    pub fn end(&self, folder: &str) -> bool {
        self.probe(&format!("s=$(cat {folder}/pid) || exit 1\npkill -TERM -s $s; sleep 1; pkill -KILL -s $s; sleep 0.3\n! pgrep -s $s >/dev/null\n")).ok()
    }
    /// The difference between the machine's clock and the runner's, in seconds.
    pub fn clock(&self) -> Option<f64> {
        // A new connection takes seconds, which would count as a wrong clock: open it first.
        self.probe("true");
        let a = now();
        let s = self.probe("date +%s.%N");
        let b = now();
        s.out.trim().parse::<f64>().ok().map(|t| t - (a + b) / 2.0)
    }
    pub fn close(&self) {
        let _ = self
            .ssh()
            .args(["-O", "exit"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}
pub fn quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', r"'\''"))
}
