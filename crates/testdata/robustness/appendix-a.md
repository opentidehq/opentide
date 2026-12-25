<!-- RFC 0044, Appendix A, as accepted on 2026-12-25 (opentidehq/specifications, CC BY 4.0). It does not change. -->

## Appendix A: The lists in full

A set is written as its `core`, then what else is known. The number is how many members a rule must name
before the lint speaks. "Look up" marks a set that never gives a finding.

### A.1 Programs

| Set | System | When | Core | Also known |
|---|---|---|---|---|
| [PowerShell 5 and PowerShell 7](https://learn.microsoft.com/powershell/scripting/whats-new/migrating-from-windows-powershell-51-to-powershell-7). PowerShell 7 reports pwsh.dll as its original file name. ISE is the editor | Windows | swap, its own code, 1 | `powershell.exe` `pwsh.exe` | `powershell_ise.exe` `pwsh.dll` |
| [Windows Script Host, with and without a window](https://learn.microsoft.com/windows-server/administration/windows-commands/cscript) | Windows | same, 1 | `wscript.exe` `cscript.exe` | none |
| [net and the program it starts](https://learn.microsoft.com/troubleshoot/windows-server/networking/net-commands-on-operating-systems). net.exe starts net1.exe for most commands, and net1.exe can be called alone | Windows | starts, 1 | `net.exe` `net1.exe` | none |
| [Python on Windows](https://docs.python.org/3/using/windows.html) | Windows | same, 1 | `python.exe` `pythonw.exe` | `python3.exe` `py.exe` `pyw.exe` |
| [Python](https://docs.python.org/3/using/unix.html). A pattern such as python* covers them all | Linux | link, 1 | `python` `python3` | `python2` `python2.7` `python3.8` `python3.9` `python3.10` `python3.11` `python3.12` `python3.13` `python3.14` `pypy` `pypy3` |
| [Java, with and without a console](https://docs.oracle.com/en/java/javase/21/docs/specs/man/java.html) | Windows | same, 1 | `java.exe` `javaw.exe` | `javaws.exe` |
| [Node.js](https://packages.debian.org/stable/nodejs). Debian installs both names | Linux | Look up | `node` `nodejs` | none |
| [JavaScript runtimes](https://bun.sh/docs) | any system | job, 2 | `node` `bun` | `nodejs` `node.exe` `bun.exe` `deno.exe` `deno` |
| [App-V injector](https://lolbas-project.github.io/lolbas/Binaries/Mavinject/) | Windows | same, 1 | `mavinject.exe` | `mavinject32.exe` `mavinject64.exe` |
| [7-Zip](https://7-zip.org/download.html) | Windows | same, 1 | `7z.exe` `7za.exe` `7zr.exe` | `7zg.exe` `7zfm.exe` |
| [7-Zip](https://7-zip.org/download.html) | Linux | same, 1 | `7z` `7za` `7zr` | `7zz` `p7zip` |
| [RAR](https://www.win-rar.com/) | Windows | job, 2 | `rar.exe` `winrar.exe` | none |
| [Netcat on Windows](https://nmap.org/ncat/) | Windows | swap, 1 | `nc.exe` `ncat.exe` | `nc64.exe` `netcat.exe` |
| [Netcat](https://gtfobins.github.io/gtfobins/nc/) | Linux | swap, 1 | `nc` `ncat` `netcat` | `nc.traditional` `nc.openbsd` `netcat.traditional` `netcat.openbsd` `socat` `socat2` `busybox` |
| [Unix shells](https://gtfobins.github.io/#+shell). A list of shells that leaves out one the system has | Linux | Look up | `sh` `bash` `dash` `zsh` `ksh` | `ash` `mksh` `csh` `tcsh` `fish` `rbash` `busybox` |
| [macOS shells](https://support.apple.com/102360). macOS ships these seven | macOS | Look up | `sh` `bash` `zsh` | `dash` `ksh` `csh` `tcsh` |
| [vi and its family](https://wiki.debian.org/DebianAlternatives). vi and vim point to vim.basic or vim.tiny on Debian | Linux | link, 1 | `vi` `vim` | `vim.basic` `vim.tiny` `vim.nox` `vim.gtk3` `vimdiff` `view` `rvim` `rview` `ex` `nvim` `busybox` |
| [awk](https://gtfobins.github.io/gtfobins/awk/) | Linux | link, 1 | `awk` `mawk` `gawk` | `nawk` `original-awk` `busybox` `goawk` |
| [grep](https://www.gnu.org/software/grep/manual/) | Linux | Look up | `grep` `egrep` `fgrep` | `zgrep` `rg` |
| [C compilers](https://gtfobins.github.io/gtfobins/gcc/) | Linux | swap, 2 | `gcc` `cc` `clang` `g++` | `c89` `c99` `tcc` `clang++` `c++` |
| [Debian packages](https://manpages.debian.org/apt) | Linux | same, 1 | `apt` `apt-get` | `aptitude` `dpkg` |
| [Red Hat packages](https://docs.redhat.com/) | Linux | swap, 1 | `yum` `dnf` | `microdnf` `dnf5` `rpm` `zypper` |
| [Python packages](https://pip.pypa.io/) | Linux | same, 1 | `pip` `pip3` | `pipx` `uv` `easy_install` |
| [Node packages](https://docs.npmjs.com/) | any system | swap, 2 | `npm` `npx` `yarn` `pnpm` | `bun` `bunx` `corepack` |
| [Create a user](https://manpages.debian.org/adduser). adduser calls useradd on Debian. On Red Hat it is a link to it | Linux | swap, 1 | `useradd` `adduser` | `newusers` |
| [Remove a user](https://manpages.debian.org/deluser) | Linux | swap, 1 | `userdel` `deluser` | none |
| [Create a group](https://manpages.debian.org/addgroup) | Linux | swap, 1 | `groupadd` `addgroup` | none |
| [Add a user to a group](https://manpages.debian.org/usermod) | Linux | Look up | `usermod` `gpasswd` `adduser` | `groupmod` `vigr` |
| [Load or remove a kernel module](https://man7.org/linux/man-pages/man8/kmod.8.html). All of them are links to kmod on current systems | Linux | link, 1 | `insmod` `modprobe` `kmod` | `rmmod` `lsmod` `depmod` `modinfo` |
| [Manage services](https://man7.org/linux/man-pages/man1/systemctl.1.html) | Linux | job, 2 | `systemctl` `service` | `initctl` `rc-service` `chkconfig` `update-rc.d` |
| [Run a container](https://docs.podman.io/). podman and nerdctl take docker's arguments | Linux | job, 2 | `docker` `podman` `nerdctl` | `ctr` `crictl` `runc` `crun` `buildah` |
| [Kubernetes client](https://docs.openshift.com/) | any system | job, 2 | `kubectl` `oc` | `k3s` `k9s` `helm` |
| [Run as another user](https://man7.org/linux/man-pages/man8/runuser.8.html) | Linux | job, 2 | `sudo` `su` `pkexec` | `doas` `run0` `runuser` `sudoedit` `setpriv` |
| [Schedule a job](https://man7.org/linux/man-pages/man1/crontab.1.html) | Linux | job, 2 | `crontab` `at` `systemd-run` | `atd` `batch` `anacron` `fcrontab` |
| [Keep running after logout](https://man7.org/linux/man-pages/man1/setsid.1.html) | Linux | job, 2 | `nohup` `setsid` | `disown` `screen` `tmux` `daemonize` |
| [Print a file](https://gtfobins.github.io/#+file-read). GTFOBins lists 199 programs that can read a file | Linux | job, 3 | `cat` `more` `less` `head` `tail` | `tac` `nl` `od` `xxd` `strings` `nano` `vi` `grep` `fgrep` `egrep` `echo` `base64` `dd` `sed` `awk` `cut` `sort` `view` |
| [Edit a file](https://gtfobins.github.io/#+file-write) | Linux | job, 2 | `vi` `vim` `nano` | `emacs` `ed` `nvim` `pico` `joe` `micro` `mcedit` `sed` `tee` |
| [Encode or decode](https://www.gnu.org/software/coreutils/manual/) | Linux | job, 2 | `base64` `base32` `openssl` | `basenc` `base16` `base64plain` `base64url` `base64mime` `base64pem` `xxd` `uudecode` `uuencode` `python` `perl` |
| [Hex dumps](https://gtfobins.github.io/gtfobins/hexdump/) | Linux | job, 2 | `xxd` `hexdump` `od` | `hd` |
| [Delete a file](https://www.gnu.org/software/coreutils/manual/) | Linux | job, 2 | `rm` `shred` `unlink` | `srm` `wipe` `find` `truncate` |
| [Copy or move a file](https://www.gnu.org/software/coreutils/manual/) | Linux | job, 2 | `cp` `mv` | `rsync` `install` `dd` `ln` |
| [Copy to or from another host](https://gtfobins.github.io/#+upload) | any system | job, 2 | `scp` `sftp` `rsync` | `ftp` `lftp` `tftp` `smbclient` `rclone` `curl` `croc` `wormhole` |
| [Change the host firewall](https://wiki.nftables.org/) | Linux | job, 2 | `iptables` `nft` `ufw` `firewall-cmd` | `ip6tables` `iptables-legacy` `iptables-nft` `iptables-restore` `ebtables` `ipset` |
| [Read or clear logs](https://man7.org/linux/man-pages/man1/journalctl.1.html) | Linux | job, 2 | `journalctl` `dmesg` `last` | `lastb` `who` `w` `utmpdump` `lastlog` |
| [Network configuration](https://man7.org/linux/man-pages/man8/ss.8.html). ip and ss replace ifconfig, route and netstat, which newer systems do not install | Linux | job, 2 | `ifconfig` `ip` `route` `netstat` `ss` | `arp` `hostname` `nmcli` `networkctl` `resolvectl` |
| [Who am I](https://www.gnu.org/software/coreutils/manual/) | Linux | job, 2 | `whoami` `id` `groups` | `who` `w` `logname` `users` |
| [List processes](https://man7.org/linux/man-pages/man1/ps.1.html) | Linux | job, 2 | `ps` `top` `pgrep` | `htop` `pstree` `pidof` `lsof` `btop` |
| [Scan a network](https://nmap.org/) | any system | job, 2 | `nmap` `masscan` `zmap` | `nc` `ncat` `rustscan` `fping` `hping3` `naabu` `arp-scan` `nbtscan` `ipscan` |
| [Change file attributes or rights](https://man7.org/linux/man-pages/man1/chattr.1.html) | Linux | job, 2 | `chmod` `chown` | `setfacl` `setcap` `chgrp` `install` `chattr` |
| [Trace or read another process](https://gtfobins.github.io/gtfobins/gdb/) | Linux | job, 2 | `gdb` `strace` | `ltrace` `gcore` `lldb` `bpftrace` `rr` |
| [Web server processes](https://github.com/elastic/detection-rules). From the longest lists in Elastic's web shell rules | Linux | job, 3 | `nginx` `httpd` `apache2` `caddy` `lighttpd` `php-fpm` | `php-cgi` `php-fcgi` `lsphp` `litespeed` `uwsgi` `gunicorn` `uvicorn` `hypercorn` `daphne` `waitress-serve` `unicorn` `puma` `frankenphp` `node` `java` `tomcat` `catalina.sh` `varnishd` `haproxy` `traefik` `apache` `openresty` `lswsctrl` `httpd.worker` `starman` `mongrel` `mongrel_rails` `rails` `thin` `resin` `yaws` `webfsd` `hiawatha` `cherokee` `h2o` `tornado` `twistd` `sw-engine-fpm` `boa` `jetty` `flask` `php-cgi.cagefs` `roadrunner` `unitd` |
| [Web server processes](https://github.com/elastic/detection-rules) | Windows | job, 2 | `w3wp.exe` `httpd.exe` `nginx.exe` `php-cgi.exe` `tomcat.exe` | `php.exe` `php-win.exe` `caddy.exe` `java.exe` `javaw.exe` `node.exe` `tomcat8.exe` `tomcat9.exe` `tomcat10.exe` `iisexpress.exe` `ws_tomcatservice.exe` `umworkerprocess.exe` `lighttpd.exe` `frankenphp.exe` `phpdbg.exe` `roadrunner.exe` `unitd.exe` `openresty.exe` `traefik.exe` `arcsoc.exe` |
| [Script languages](https://gtfobins.github.io/#+reverse-shell) | any system | job, 2 | `python` `perl` `ruby` `php` | `python3` `lua` `node` `tclsh` `awk` `julia` `deno` `bun` `jrunscript` `jjs` `osascript` |
| [Programs that open a reverse shell](https://gtfobins.github.io/#+reverse-shell) | Linux | job, 2 | `nc` `ncat` `netcat` `socat` | `bash` `python` `perl` `php` `ruby` `busybox` `gawk` `go` `jjs` `jrunscript` `julia` `lua` `node` `openssl` `tclsh` `telnet` `zsh` `code` `socket` |
| [Download a file](https://gtfobins.github.io/#+download) | Linux | job, 2 | `curl` `wget` | `aria2c` `ftp` `tftp` `scp` `sftp` `smbclient` `lwp-download` `openssl` `nc` `socat` `whois` `finger` `python` `perl` `php` `ruby` `node` `lua` `julia` `jrunscript` `jjs` `busybox` `httpie` `axel` `yum` `apt-get` `dpkg` `git` |
| [Send a file out](https://gtfobins.github.io/#+upload) | Linux | job, 3 | `scp` `rsync` `sftp` `ftp` | `curl` `wget` `tftp` `smbclient` `nc` `socat` `openssl` `busybox` `python` `perl` `php` `ruby` `node` `whois` `finger` `restic` `rclone` `tailscale` `kubectl` `aws` `gsutil` `azcopy` |
| [Capture network traffic](https://attack.mitre.org/techniques/T1040/) | any system | job, 2 | `tcpdump` `tshark` `dumpcap` | `wireshark` `ngrep` `ettercap` `bettercap` `pktmon.exe` `netsh.exe` `windump.exe` |
| [SSH server processes](https://www.openssh.com/releasenotes.html). OpenSSH 9.8 moved each session into sshd-session | Linux | job, 2 | `sshd` `sshd-session` | `sshd-auth` `dropbear` |
| [Chat programs](https://github.com/SigmaHQ/sigma) | any system | job, 2 | `teams.exe` `slack.exe` `discord.exe` | `ms-teams.exe` `msteams.exe` `zoom.exe` `telegram.exe` `whatsapp.exe` `signal.exe` `webex.exe` `skype.exe` |
| [Windows processes that only the system starts](https://learn.microsoft.com/sysinternals/resources/windows-internals) | Windows | job, 3 | `smss.exe` `csrss.exe` `wininit.exe` `winlogon.exe` `services.exe` `lsass.exe` | `lsaiso.exe` `svchost.exe` `fontdrvhost.exe` `dwm.exe` `logonui.exe` `userinit.exe` `spoolsv.exe` `taskhostw.exe` `wermgr.exe` |
| [Terminals and shells](https://learn.microsoft.com/windows/terminal/) | Windows | job, 2 | `cmd.exe` `powershell.exe` `pwsh.exe` | `wt.exe` `windowsterminal.exe` `openconsole.exe` `conhost.exe` `powershell_ise.exe` `bash.exe` `wsl.exe` |
| [Stop a process](https://man7.org/linux/man-pages/man1/pgrep.1.html) | Linux | job, 2 | `kill` `pkill` `killall` | `killall5` `skill` `xkill` `fuser` `systemctl` `busybox` |
| [Search for files](https://man7.org/linux/man-pages/man1/find.1.html) | Linux | job, 2 | `find` `locate` | `mlocate` `plocate` `grep` `egrep` `fgrep` `rg` `fd` `ls` `tree` `whereis` `which` |
| [Encrypt with GnuPG](https://www.gnupg.org/documentation/manuals/gnupg/) | any system | link, 1 | `gpg` `gpg2` | `gpg.exe` `gpg2.exe` `gpgsm` |
| [sh](https://wiki.debian.org/Shell). sh is dash on Debian and Ubuntu, bash on Red Hat and busybox on Alpine | Linux | link, 1 | `sh` `dash` | `bash` `busybox` |
| [nc](https://wiki.debian.org/DebianAlternatives). nc points to nc.openbsd or nc.traditional on Debian and to ncat on Red Hat | Linux | link, 1 | `nc` `ncat` | `nc.openbsd` `nc.traditional` `busybox` |
| [Shut down](https://man7.org/linux/man-pages/man8/reboot.8.html). All of them are links to systemctl under systemd | Linux | Look up | `reboot` `shutdown` `poweroff` `halt` `systemctl` | `init` `telinit` |
| [iptables](https://wiki.debian.org/nftables). iptables points to xtables-nft-multi | Linux | Look up | `iptables` `xtables-nft-multi` | `xtables-legacy-multi` `iptables-nft` `iptables-legacy` |
| [Compilers](https://wiki.debian.org/DebianAlternatives). gcc points to a file with the architecture and version in its name | Linux | Look up | `gcc` `cc` | `x86_64-linux-gnu-gcc-*` `aarch64-linux-gnu-gcc-*` `clang-*` |
| [Alpine and small containers](https://busybox.net/downloads/BusyBox.html). One file does the work of hundreds of commands. The path in the log is /bin/busybox for all of them | Linux | Look up | `busybox` | `sh` `ash` `wget` `nc` `vi` `awk` `cat` `cp` `mv` `rm` `ls` `ps` `chmod` `chown` `crontab` `nohup` `base64` `xxd` `tar` `gzip` `unzip` `find` `grep` `sed` `telnet` `tftp` `ftpget` `httpd` |
| [Download a file](https://www.loobins.io/binaries/nscurl/). nscurl adds no quarantine flag | macOS | job, 2 | `curl` `nscurl` | `osascript` `python3` `ruby` `perl` `php` `swift` `wget` `scp` `sftp` |
| [Create or change a user](https://www.loobins.io/binaries/sysadminctl/) | macOS | job, 2 | `dscl` `sysadminctl` `dseditgroup` | `dscacheutil` `pwpolicy` `createhomedir` |
| [Read passwords](https://www.loobins.io/binaries/security/) | macOS | job, 2 | `security` `osascript` | `sqlite3` `dscl` `sysadminctl` |
| [Load an agent or a daemon](https://www.loobins.io/binaries/launchctl/) | macOS | job, 2 | `launchctl` `osascript` | `sfltool` `defaults` `plutil` `PlistBuddy` `crontab` |
| [Edit a plist](https://www.loobins.io/binaries/defaults/) | macOS | job, 2 | `defaults` `plutil` `PlistBuddy` | `sed` `cp` `python3` |
| [Take a screenshot](https://www.loobins.io/binaries/screencapture/) | macOS | job, 2 | `screencapture` `osascript` | `ffmpeg` `swift` |
| [Turn off Gatekeeper](https://www.loobins.io/binaries/xattr/) | macOS | job, 2 | `spctl` `xattr` | `csrutil` `tccutil` `profiles` |
| [Pack files](https://www.loobins.io/binaries/ditto/) | macOS | job, 2 | `zip` `ditto` `tar` | `hdiutil` `7z` `rar` `gzip` |
| [System information](https://www.loobins.io/binaries/system_profiler/) | macOS | job, 2 | `system_profiler` `sw_vers` `sysctl` | `ioreg` `uname` `hostinfo` `scutil` |
| [Download a file](https://lolbas-project.github.io/#/download). LOLBAS lists 59. mshta, msiexec and regsvr32 fetch and run in one step | Windows | job, 2 | `certutil.exe` `bitsadmin.exe` `curl.exe` | `wget.exe` `powershell.exe` `pwsh.exe` `certreq.exe` `certoc.exe` `desktopimgdownldr.exe` `esentutl.exe` `expand.exe` `extrac32.exe` `finger.exe` `ftp.exe` `tftp.exe` `hh.exe` `ieexec.exe` `imewdbld.exe` `installutil.exe` `ldifde.exe` `makecab.exe` `diantz.exe` `mpcmdrun.exe` `mshta.exe` `msiexec.exe` `msxsl.exe` `msedge.exe` `printbrm.exe` `presentationhost.exe` `replace.exe` `xwizard.exe` `winget.exe` `appinstaller.exe` `cmdl32.exe` `configsecuritypolicy.exe` `squirrel.exe` `update.exe` `wsl.exe` `excel.exe` `winword.exe` `powerpnt.exe` |
| [Run a DLL](https://lolbas-project.github.io/#/execute) | Windows | job, 2 | `rundll32.exe` `regsvr32.exe` | `control.exe` `odbcconf.exe` `mavinject.exe` `regasm.exe` `regsvcs.exe` `installutil.exe` `msiexec.exe` `certoc.exe` `xwizard.exe` `verclsid.exe` `register-cimprovider.exe` `rasautou.exe` |
| [Run a script file](https://lolbas-project.github.io/#/execute) | Windows | job, 2 | `wscript.exe` `cscript.exe` `mshta.exe` `powershell.exe` `cmd.exe` | `pwsh.exe` `regsvr32.exe` `msxsl.exe` `wmic.exe` `cmstp.exe` `scriptrunner.exe` `hh.exe` `bash.exe` `wsl.exe` `python.exe` `node.exe` |
| [.NET tools that run code](https://lolbas-project.github.io/#/awl%20bypass). regasm and regsvcs take the same assembly | Windows | swap, 1 | `regasm.exe` `regsvcs.exe` | `installutil.exe` `msbuild.exe` `csi.exe` `rcsi.exe` `dnx.exe` `aspnet_compiler.exe` `microsoft.workflow.compiler.exe` `addinprocess.exe` `addinprocess32.exe` |
| [Compile code](https://lolbas-project.github.io/#/compile) | Windows | job, 2 | `csc.exe` `vbc.exe` `jsc.exe` | `ilasm.exe` `msbuild.exe` `cvtres.exe` `fsi.exe` `dotnet.exe` |
| [Start a program through another one](https://lolbas-project.github.io/#/execute) | Windows | job, 2 | `forfiles.exe` `pcalua.exe` | `scriptrunner.exe` `wmic.exe` `explorer.exe` `cmd.exe` `bash.exe` `wsl.exe` `syncappvpublishingserver.exe` `appvlp.exe` `ssh.exe` `wt.exe` `runscripthelper.exe` `waitfor.exe` `openconsole.exe` `conhost.exe` |
| [Schedule a task](https://learn.microsoft.com/windows-server/administration/windows-commands/schtasks). at.exe is refused since Windows 8 and Server 2012. The COM interface starts neither | Windows | job, 2 | `schtasks.exe` `at.exe` | `powershell.exe` `pwsh.exe` `wmic.exe` `taskeng.exe` |
| [Create or change a service](https://learn.microsoft.com/windows-server/administration/windows-commands/sc-create) | Windows | job, 2 | `sc.exe` | `net.exe` `net1.exe` `powershell.exe` `pwsh.exe` `wmic.exe` `reg.exe` `psservice.exe` `nssm.exe` `instsrv.exe` |
| [Change the registry](https://lolbas-project.github.io/#/ads) | Windows | job, 2 | `reg.exe` `regedit.exe` | `regini.exe` `powershell.exe` `pwsh.exe` `wmic.exe` `regedt32.exe` |
| [Delete shadow copies](https://learn.microsoft.com/windows-server/administration/windows-commands/vssadmin-delete-shadows). WMI and COM can delete them with no process at all | Windows | job, 2 | `vssadmin.exe` `wmic.exe` | `wbadmin.exe` `diskshadow.exe` `powershell.exe` `pwsh.exe` `bcdedit.exe` `vshadow.exe` |
| [Dump a process's memory](https://lolbas-project.github.io/#/dump) | Windows | job, 2 | `procdump.exe` `rundll32.exe` | `procdump64.exe` `taskmgr.exe` `comsvcs.dll` `createdump.exe` `dump64.exe` `dumpminitool.exe` `rdrleakdiag.exe` `sqldumper.exe` `tttracer.exe` `adplus.exe` `werfault.exe` `processhacker.exe` `procexp.exe` `procexp64.exe` |
| [Copy the Active Directory database](https://lolbas-project.github.io/#/dump) | Windows | job, 2 | `ntdsutil.exe` `vssadmin.exe` | `dsdbutil.exe` `diskshadow.exe` `esentutl.exe` `wbadmin.exe` `vshadow.exe` `wmic.exe` |
| [Copy a file that is in use](https://lolbas-project.github.io/#/copy) | Windows | job, 2 | `esentutl.exe` | `diskshadow.exe` `vssadmin.exe` `extrac32.exe` `expand.exe` `print.exe` `robocopy.exe` `rawcopy.exe` `rawcopy64.exe` |
| [Copy files](https://lolbas-project.github.io/#/copy) | Windows | job, 2 | `robocopy.exe` `xcopy.exe` | `cmd.exe` `esentutl.exe` `expand.exe` `extrac32.exe` `replace.exe` `print.exe` `colorcpl.exe` `makecab.exe` `bitsadmin.exe` `tar.exe` |
| [Pack files](https://attack.mitre.org/techniques/T1560/001/) | Windows | job, 2 | `rar.exe` `7z.exe` | `7za.exe` `7zr.exe` `tar.exe` `makecab.exe` `diantz.exe` `zip.exe` `winzip32.exe` `winzip64.exe` `wzzip.exe` `powershell.exe` `compact.exe` `peazip.exe` `winrar.exe` |
| [Change file rights](https://learn.microsoft.com/windows-server/administration/windows-commands/icacls) | Windows | swap, 1 | `icacls.exe` `cacls.exe` | `xcacls.exe` `takeown.exe` `subinacl.exe` `setacl.exe` `powershell.exe` |
| [Run on another host](https://attack.mitre.org/techniques/T1569/002/) | Windows | job, 2 | `psexec.exe` `wmic.exe` `winrs.exe` | `psexec64.exe` `psexesvc.exe` `paexec.exe` `schtasks.exe` `sc.exe` `at.exe` `powershell.exe` `pwsh.exe` `mstsc.exe` `ssh.exe` `csexec.exe` `remcom.exe` |
| [Who and where am I](https://attack.mitre.org/techniques/T1033/) | Windows | job, 3 | `whoami.exe` `systeminfo.exe` `hostname.exe` `ipconfig.exe` | `net.exe` `net1.exe` `quser.exe` `qwinsta.exe` `query.exe` `tasklist.exe` `netstat.exe` `route.exe` `arp.exe` `wmic.exe` `klist.exe` `cmdkey.exe` |
| [Look around a domain](https://attack.mitre.org/techniques/T1482/) | Windows | job, 2 | `nltest.exe` `net.exe` `dsquery.exe` | `net1.exe` `adfind.exe` `csvde.exe` `ldifde.exe` `dsget.exe` `setspn.exe` `gpresult.exe` `klist.exe` `nslookup.exe` `powershell.exe` `sharphound.exe` `adexplorer.exe` `adexplorer64.exe` |
| [List sessions](https://learn.microsoft.com/windows-server/administration/windows-commands/query). query user and query session start quser and qwinsta | Windows | starts, 1 | `query.exe` `quser.exe` `qwinsta.exe` | `qprocess.exe` `qappsrv.exe` |
| [Search text](https://learn.microsoft.com/windows-server/administration/windows-commands/findstr). Named here so that a rule which wants tasklist and findstr in one event is found | Windows | Look up | `findstr.exe` | `find.exe` |
| [List processes](https://learn.microsoft.com/windows-server/administration/windows-commands/tasklist) | Windows | job, 2 | `tasklist.exe` | `qprocess.exe` `wmic.exe` `powershell.exe` `pwsh.exe` `pslist.exe` `pslist64.exe` |
| [Stop a process](https://learn.microsoft.com/windows-server/administration/windows-commands/taskkill) | Windows | job, 2 | `taskkill.exe` | `tskill.exe` `wmic.exe` `powershell.exe` `pwsh.exe` `pskill.exe` `pskill64.exe` `ntsd.exe` `net.exe` `sc.exe` |
| [Clear or stop event logs](https://learn.microsoft.com/windows-server/administration/windows-commands/wevtutil) | Windows | job, 2 | `wevtutil.exe` | `powershell.exe` `pwsh.exe` `wmic.exe` `auditpol.exe` `logman.exe` `reg.exe` `sc.exe` `net.exe` `mmc.exe` |
| [Change the firewall](https://learn.microsoft.com/windows-server/administration/windows-commands/netsh-advfirewall) | Windows | job, 2 | `netsh.exe` | `powershell.exe` `pwsh.exe` `reg.exe` `sc.exe` `wmic.exe` |
| [Wipe free space or a disk](https://lolbas-project.github.io/#/tamper) | Windows | job, 2 | `cipher.exe` `sdelete.exe` | `sdelete64.exe` `fsutil.exe` `format.com` `diskpart.exe` |
| [Programs that raise themselves](https://lolbas-project.github.io/#/uac%20bypass) | Windows | job, 2 | `fodhelper.exe` `computerdefaults.exe` `eventvwr.exe` `sdclt.exe` `wsreset.exe` | `slui.exe` `cmstp.exe` `iscsicpl.exe` `odbcad32.exe` `eudcedit.exe` `mmc.exe` `changepk.exe` `silentcleanup.exe` `msconfig.exe` `perfmon.exe` `colorcpl.exe` |
| [Tunnels](https://attack.mitre.org/techniques/T1572/) | any system | job, 2 | `ngrok.exe` `plink.exe` `ssh.exe` | `cloudflared.exe` `chisel.exe` `ligolo.exe` `devtunnel.exe` `code-tunnel.exe` `tailscale.exe` `frpc.exe` `gost.exe` `rclone.exe` `netsh.exe` `zerotier-one.exe` `localtonet.exe` `pinggy.exe` |
| [Copy to cloud storage](https://attack.mitre.org/techniques/T1567/002/) | any system | job, 2 | `rclone.exe` | `azcopy.exe` `megacmd.exe` `megasync.exe` `megacmdserver.exe` `winscp.exe` `winscp.com` `s3browser-con.exe` `aws.exe` `gsutil` `restic.exe` `filezilla.exe` `pscp.exe` `psftp.exe` `s5cmd.exe` `cyberduck.exe` `duck.exe` |
| [Office programs that start others](https://github.com/SigmaHQ/sigma) | Windows | job, 2 | `winword.exe` `excel.exe` `powerpnt.exe` | `mspub.exe` `visio.exe` `msaccess.exe` `onenote.exe` `onenotem.exe` `onenoteim.exe` `winproj.exe` `graph.exe` `eqnedt32.exe` `wordpad.exe` `wordview.exe` `olk.exe` `fltldr.exe` `outlook.exe` |
| [PDF readers that start others](https://github.com/elastic/detection-rules) | Windows | job, 2 | `acrord32.exe` `acrobat.exe` | `foxitpdfreader.exe` `foxitreader.exe` `rdrcef.exe` `acrocef.exe` `sumatrapdf.exe` `pdfxedit.exe` `nitropdf.exe` |
| [Browsers](https://github.com/elastic/detection-rules) | any system | job, 2 | `chrome.exe` `msedge.exe` `firefox.exe` | `brave.exe` `opera.exe` `vivaldi.exe` `iexplore.exe` `whale.exe` `dragon.exe` `msedgewebview2.exe` `browser.exe` `safari` `chromium.exe` `arc.exe` `tor.exe` `waterfox.exe` `librewolf.exe` `microsoftedge.exe` `comet.exe` |
| [Archivers that start a file](https://github.com/elastic/detection-rules) | Windows | job, 2 | `winrar.exe` `7zfm.exe` | `7zg.exe` `winzip32.exe` `winzip64.exe` `peazip.exe` `bandizip.exe` `explorer.exe` |
| [Coding agents and local models](https://github.com/elastic/detection-rules) | any system | job, 2 | `claude` `codex` `gemini-cli` `copilot` `cursor` | `claude.exe` `codex.exe` `grok` `qwen` `textgen` `text-generation-webui` `oobabooga` `lm_studio` `genaiscript` `llama-cli` `llama-server` `vllm` `cursor.exe` `windsurf` `aider` `ollama` `lmstudio` `jan` `gpt4all` `koboldcpp` `opencode` `goose` `amp` |

**Sysinternals.** Each tool below has a 64-bit build with `64` before `.exe`. They are `same`, 1, on
Windows: `accesschk.exe` `adexplorer.exe` `adinsight.exe` `adrestore.exe` `autologon.exe` `autoruns.exe`
`autorunsc.exe` `bginfo.exe` `cacheset.exe` `clockres.exe` `contig.exe` `coreinfo.exe` `coreinfoex.exe`
`dbgview.exe` `dbgviewcli.exe` `desktops.exe` `disk2vhd.exe` `diskext.exe` `diskmon.exe` `diskview.exe`
`du.exe` `findlinks.exe` `handle.exe` `hex2dec.exe` `junction.exe` `listdlls.exe` `livekd.exe` `loadord.exe`
`loadordc.exe` `logonsessions.exe` `movefile.exe` `notmyfault.exe` `notmyfaultc.exe` `ntfsinfo.exe`
`pendmoves.exe` `pipelist.exe` `procdump.exe` `procexp.exe` `procmon.exe` `procmonc.exe` `psexec.exe`
`psfile.exe` `psgetsid.exe` `psinfo.exe` `pskill.exe` `pslist.exe` `psloggedon.exe` `psloglist.exe`
`pspasswd.exe` `psping.exe` `psservice.exe` `psshutdown.exe` `pssuspend.exe` `rammap.exe` `regdelnull.exe`
`ru.exe` `sdelete.exe` `shareenum.exe` `sigcheck.exe` `streams.exe` `strings.exe` `sync.exe` `sysmon.exe`
`tcpvcon.exe` `tcpview.exe` `testlimit.exe` `vmmap.exe` `volumeid.exe` `whois.exe` `winobj.exe`
`zoomit.exe`.

### A.2 What other projects list

These projects say what a program can do, by function. They are GPL-3.0, so their lists are linked here and
not copied.

| Project | Programs of | Ask it |
|---|---|---|
| [LOLBAS](https://lolbas-project.github.io/) | Windows | what else can download, run, compile, copy or dump |
| [GTFOBins](https://gtfobins.github.io/) | Unix | what else can start a shell, read or write a file, upload or download |
| [LOOBins](https://www.loobins.io/) | macOS | what else can discover, collect, persist or steal credentials |

### A.3 Operations

| Set | Log | When | Core | Also known |
|---|---|---|---|---|
| [Attach a managed policy](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsidentityandaccessmanagementiam.html). An inline policy or a new version of an attached policy gives the same rights | AWS CloudTrail | job, 2 | `AttachUserPolicy` `AttachRolePolicy` `AttachGroupPolicy` | `PutUserPolicy` `PutRolePolicy` `PutGroupPolicy` `CreatePolicyVersion` `SetDefaultPolicyVersion` `AddUserToGroup` |
| [Write an inline policy](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsidentityandaccessmanagementiam.html) | AWS CloudTrail | job, 2 | `PutUserPolicy` `PutRolePolicy` `PutGroupPolicy` | `AttachUserPolicy` `AttachRolePolicy` `AttachGroupPolicy` `CreatePolicyVersion` |
| [Take a policy away](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsidentityandaccessmanagementiam.html) | AWS CloudTrail | job, 2 | `DetachUserPolicy` `DetachRolePolicy` `DetachGroupPolicy` | `DeleteUserPolicy` `DeleteRolePolicy` `DeleteGroupPolicy` `DeletePolicy` |
| [Change a managed policy](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsidentityandaccessmanagementiam.html) | AWS CloudTrail | job, 2 | `CreatePolicyVersion` `SetDefaultPolicyVersion` | `CreatePolicy` |
| [Remove a permissions boundary](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsidentityandaccessmanagementiam.html) | AWS CloudTrail | job, 2 | `DeleteUserPermissionsBoundary` `DeleteRolePermissionsBoundary` | `PutUserPermissionsBoundary` `PutRolePermissionsBoundary` |
| [Give a user a new way to sign in](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsidentityandaccessmanagementiam.html) | AWS CloudTrail | job, 2 | `CreateAccessKey` `CreateLoginProfile` | `UpdateLoginProfile` `CreateServiceSpecificCredential` `UploadSSHPublicKey` `UploadSigningCertificate` `ResetServiceSpecificCredential` `UpdateAccessKey` |
| [Remove MFA](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsidentityandaccessmanagementiam.html) | AWS CloudTrail | job, 2 | `DeactivateMFADevice` `DeleteVirtualMFADevice` | none |
| [Trust another identity provider](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsidentityandaccessmanagementiam.html) | AWS CloudTrail | job, 2 | `CreateSAMLProvider` `CreateOpenIDConnectProvider` | `UpdateSAMLProvider` `AddClientIDToOpenIDConnectProvider` `UpdateOpenIDConnectProviderThumbprint` `CreateTrustAnchor` |
| [Get temporary credentials](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awssecuritytokenservice.html) | AWS CloudTrail | job, 2 | `AssumeRole` `AssumeRoleWithSAML` `AssumeRoleWithWebIdentity` | `GetSessionToken` `GetFederationToken` `AssumeRoot` `GetRoleCredentials` `CreateSession` |
| [Blind CloudTrail](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awscloudtrail.html). PutEventSelectors can leave the trail running and record nothing | AWS CloudTrail | job, 2 | `StopLogging` `DeleteTrail` | `UpdateTrail` `PutEventSelectors` `PutInsightSelectors` `DeleteEventDataStore` `StopEventDataStoreIngestion` `PutBucketLifecycle` `DeleteBucketPolicy` |
| [Blind AWS Config](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsconfig.html) | AWS CloudTrail | job, 2 | `StopConfigurationRecorder` `DeleteConfigurationRecorder` `DeleteDeliveryChannel` | `DeleteConfigRule` `PutConfigurationRecorder` `DeleteConfigurationAggregator` `DeleteRetentionConfiguration` |
| [Blind GuardDuty](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonguardduty.html). A filter that archives findings hides them without switching anything off | AWS CloudTrail | job, 2 | `DeleteDetector` `UpdateDetector` | `StopMonitoringMembers` `DisassociateMembers` `DeleteMembers` `DisassociateFromAdministratorAccount` `DisassociateFromMasterAccount` `CreateFilter` `CreateIPSet` `UpdateIPSet` `DeletePublishingDestination` `ArchiveFindings` |
| [Blind Security Hub](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awssecurityhub.html) | AWS CloudTrail | job, 2 | `DisableSecurityHub` `DisableSecurityHubV2` | `BatchUpdateFindings` `BatchUpdateFindingsV2` `BatchDisableStandards` `DisassociateMembers` `DeleteInsight` `UpdateFindings` |
| [Blind the network logs](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html) | AWS CloudTrail | job, 2 | `DeleteFlowLogs` | `DeleteLogGroup` `DeleteLogStream` `PutRetentionPolicy` `DeleteResolverQueryLogConfig` |
| [Silence an alarm](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazoncloudwatch.html) | AWS CloudTrail | job, 2 | `DeleteAlarms` `DisableAlarmActions` | `PutMetricAlarm` `SetAlarmState` `DeleteRule` `DisableRule` `RemoveTargets` |
| [Delete stored logs](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazoncloudwatchlogs.html) | AWS CloudTrail | job, 2 | `DeleteLogGroup` `DeleteLogStream` | `PutRetentionPolicy` |
| [Remove a web firewall](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awswafv2.html) | AWS CloudTrail | job, 2 | `DeleteWebACL` `DisassociateWebACL` | `DeleteRule` `DeleteRuleGroup` `UpdateWebACL` `DeleteLoggingConfiguration` |
| [Open a security group](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html). ModifySecurityGroupRules changes a rule in place | AWS CloudTrail | job, 2 | `AuthorizeSecurityGroupIngress` | `ModifySecurityGroupRules` `AuthorizeSecurityGroupEgress` `ModifyInstanceAttribute` `ModifyNetworkInterfaceAttribute` `AuthorizeDBSecurityGroupIngress` |
| [Change a network ACL](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html) | AWS CloudTrail | job, 2 | `CreateNetworkAclEntry` `ReplaceNetworkAclEntry` | `DeleteNetworkAclEntry` `CreateNetworkAcl` `ReplaceNetworkAclAssociation` |
| [Change a route](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html) | AWS CloudTrail | job, 2 | `CreateRoute` `ReplaceRoute` | `DeleteRoute` `CreateRouteTable` `ReplaceRouteTableAssociation` `AssociateRouteTable` |
| [Share a disk or database copy](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html) | AWS CloudTrail | job, 2 | `ModifySnapshotAttribute` | `ModifyDBSnapshotAttribute` `ModifyDBClusterSnapshotAttribute` `ModifyImageAttribute` `CopySnapshot` `CreateStoreImageTask` `ExportImage` `CreateInstanceExportTask` `AuthorizeSnapshotAccess` |
| [Take an image out](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html) | AWS CloudTrail | job, 2 | `ExportImage` `CreateInstanceExportTask` | `CreateStoreImageTask` `ModifyImageAttribute` `CopyImage` |
| [Read or change user data](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html) | AWS CloudTrail | job, 2 | `ModifyInstanceAttribute` | `DescribeInstanceAttribute` `RunInstances` `CreateLaunchTemplate` `CreateLaunchTemplateVersion` |
| [Start machines](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html) | AWS CloudTrail | job, 2 | `RunInstances` | `StartInstances` `RequestSpotInstances` `RequestSpotFleet` `CreateFleet` `CreateAutoScalingGroup` `UpdateAutoScalingGroup` |
| [Get a key onto a machine](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonec2.html) | AWS CloudTrail | job, 2 | `CreateKeyPair` `ImportKeyPair` | `SendSSHPublicKey` `SendSerialConsoleSSHPublicKey` |
| [Open a shell on a machine](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awssystemsmanager.html) | AWS CloudTrail | job, 2 | `SendCommand` `StartSession` | `ResumeSession` `CreateAssociation` `StartAutomationExecution` `SendSSHPublicKey` `ExecuteCommand` |
| [Read a secret](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awssecretsmanager.html) | AWS CloudTrail | job, 2 | `GetSecretValue` | `BatchGetSecretValue` `GetParameter` `GetParameters` `GetParametersByPath` `GetParameterHistory` `Decrypt` |
| [Read a parameter](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awssystemsmanager.html) | AWS CloudTrail | job, 2 | `GetParameter` `GetParameters` | `GetParametersByPath` `GetParameterHistory` |
| [List a bucket](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazons3.html) | AWS CloudTrail | same, 1 | `ListObjects` `ListObjectsV2` | `ListObjectVersions` |
| [Copy an object](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazons3.html) | AWS CloudTrail | job, 2 | `GetObject` `CopyObject` | `SelectObjectContent` `UploadPartCopy` `CreateJob` `PutBucketReplication` |
| [Open a bucket](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazons3.html) | AWS CloudTrail | job, 2 | `PutBucketPolicy` `PutBucketAcl` | `DeleteBucketPolicy` `DeletePublicAccessBlock` `PutPublicAccessBlock` `PutObjectAcl` `PutAccessPointPolicy` `PutBucketWebsite` `PutBucketCors` |
| [Delete data](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazons3.html) | AWS CloudTrail | job, 2 | `DeleteObject` `DeleteObjects` | `DeleteBucket` `PutBucketLifecycle` `PutBucketLifecycleConfiguration` `PutLifecycleConfiguration` `PutBucketVersioning` |
| [Make a key unusable](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awskeymanagementservice.html) | AWS CloudTrail | job, 2 | `DisableKey` `ScheduleKeyDeletion` | `DeleteImportedKeyMaterial` `PutKeyPolicy` `DeleteAlias` `RevokeGrant` `RetireGrant` |
| [Change a database](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonrds.html) | AWS CloudTrail | job, 2 | `ModifyDBInstance` `ModifyDBCluster` | `ResetDBParameterGroup` `ModifyDBParameterGroup` `ModifyDBClusterParameterGroup` |
| [Delete a database](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonrds.html) | AWS CloudTrail | job, 2 | `DeleteDBInstance` `DeleteDBCluster` | `DeleteGlobalCluster` `DeleteDBSnapshot` `DeleteDBClusterSnapshot` `DeleteDBInstanceAutomatedBackup` |
| [Restore a copy](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonrds.html) | AWS CloudTrail | job, 2 | `RestoreDBInstanceFromDBSnapshot` | `RestoreDBInstanceToPointInTime` `RestoreDBInstanceFromS3` `RestoreDBClusterFromSnapshot` `RestoreDBClusterToPointInTime` `StartExportTask` |
| [Delete a backup](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsbackup.html) | AWS CloudTrail | job, 2 | `DeleteRecoveryPoint` `DeleteBackupVault` | `DeleteBackupPlan` `DeleteBackupVaultLockConfiguration` `DisassociateRecoveryPoint` `UpdateRecoveryPointLifecycle` `DeleteSnapshot` |
| [Change a function](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awslambda.html). CloudTrail adds a date to these names, for example UpdateFunctionCode20150331v2. Match the start | AWS CloudTrail | job, 2 | `UpdateFunctionCode` `UpdateFunctionConfiguration` | `CreateFunction` `PublishLayerVersion` `PublishVersion` `UpdateAlias` `CreateEventSourceMapping` `AddPermission` |
| [Expose a function](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awslambda.html) | AWS CloudTrail | job, 2 | `CreateFunctionUrlConfig` | `UpdateFunctionUrlConfig` `AddPermission` |
| [Run a function](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awslambda.html) | AWS CloudTrail | same, 1 | `Invoke` `InvokeAsync` | `InvokeWithResponseStream` |
| [Call a model](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonbedrock.html) | AWS CloudTrail | same, 1 | `InvokeModel` `Converse` | `InvokeModelWithResponseStream` `ConverseStream` `InvokeModelWithBidirectionalStream` `StartAsyncInvoke` `CreateModelInvocationJob` |
| [Blind Bedrock](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonbedrock.html) | AWS CloudTrail | job, 2 | `DeleteModelInvocationLoggingConfiguration` | `PutModelInvocationLoggingConfiguration` `DeleteGuardrail` `UpdateGuardrail` |
| [Send mail](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonses.html) | AWS CloudTrail | same, 1 | `SendEmail` `SendRawEmail` | `SendBulkEmail` `SendTemplatedEmail` `SendBulkTemplatedEmail` `SendCustomVerificationEmail` |
| [Leave the organization's guard rails](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsorganizations.html) | AWS CloudTrail | job, 2 | `LeaveOrganization` `RemoveAccountFromOrganization` | `DetachPolicy` `DeletePolicy` `DisablePolicyType` `UpdatePolicy` `MoveAccount` |
| [Give access through Identity Center](https://docs.aws.amazon.com/service-authorization/latest/reference/list_awsiamidentitycenter.html) | AWS CloudTrail | job, 2 | `CreateAccountAssignment` | `AttachManagedPolicyToPermissionSet` `PutInlinePolicyToPermissionSet` `ProvisionPermissionSet` `CreateGroupMembership` `AttachCustomerManagedPolicyReferenceToPermissionSet` |
| [Give access to a cluster](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonelastickubernetesservice.html) | AWS CloudTrail | job, 2 | `CreateAccessEntry` `AssociateAccessPolicy` | `UpdateAccessEntry` `UpdateClusterConfig` `AssociateIdentityProviderConfig` |
| [Change an image](https://docs.aws.amazon.com/service-authorization/latest/reference/list_amazonelasticcontainerregistry.html) | AWS CloudTrail | job, 2 | `PutImage` | `BatchDeleteImage` `SetRepositoryPolicy` `PutRegistryPolicy` `PutReplicationConfiguration` `PutLifecyclePolicy` |
| [Give a directory role](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities). PIM writes its own names for the same change | Entra audit log | job, 2 | `Add member to role` `Add eligible member to role` | `Add member to role completed (PIM activation)` `Add member to role in PIM requested (permanent)` `Add member to role in PIM requested (timebound)` `Add eligible member to role in PIM requested (permanent)` `Add eligible member to role in PIM requested (timebound)` `Add eligible member to role in PIM completed (timebound)` `Add eligible member to role in PIM completed (permanent)` `Add member to role outside of PIM (permanent)` `Add scoped member to role` |
| [Give an application a credential](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | same, 1 | `Add service principal credentials` `Update application – Certificates and secrets management` | `Update application` `Update service principal` |
| [Give an application rights](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | job, 2 | `Add delegated permission grant` `Add app role assignment to service principal` | `Consent to application` `Add app role assignment grant to user` `Update application` `Add OAuth2PermissionGrant` |
| [Take ownership of an application](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | job, 2 | `Add owner to application` `Add owner to service principal` | `Add owner to group` |
| [Weaken conditional access](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | job, 2 | `Update conditional access policy` `Delete conditional access policy` | `Add conditional access policy` `Update named location` `Add named location` `Delete named location` `Update policy` |
| [Change a user's sign-in methods](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | job, 2 | `User registered security info` `Admin registered security info` | `User deleted security info` `Admin deleted security info` `User changed default security info` `Admin updated security info` `User updated security info` `Update user` `Disable Strong Authentication` `Add Windows Hello for Business credential` `Add Passkey (device-bound) security key` |
| [Set a password](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | job, 2 | `Reset user password` `Reset password (by admin)` | `Change user password` `Change password (self-service)` `Reset password (self-service)` `Update user` |
| [Federate a domain](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | job, 2 | `Set domain authentication` `Set federation settings on domain` | `Add unverified domain` `Add verified domain` `Verify domain` `Update domain` |
| [Bring in a device](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | job, 2 | `Add device` `Register device` | `Add registered owner to device` `Add registered users to device` `Update device` |
| [Bring in a guest](https://learn.microsoft.com/en-us/entra/identity/monitoring-health/reference-audit-activities) | Entra audit log | job, 2 | `Invite external user` | `Add user` `Redeem external user invite` `Create user` `Invite external user with reset invitation status` |
| [Hide or forward mail with a rule](https://learn.microsoft.com/en-us/powershell/module/exchange/new-inboxrule). Outlook on the desktop logs UpdateInboxRules | Microsoft 365 audit log | job, 2 | `New-InboxRule` `Set-InboxRule` | `UpdateInboxRules` `Enable-InboxRule` `Set-Mailbox` `New-TransportRule` `Set-TransportRule` `Set-MailboxJunkEmailConfiguration` |
| [Reroute mail for everyone](https://learn.microsoft.com/en-us/powershell/module/exchange/new-transportrule) | Microsoft 365 audit log | job, 2 | `New-TransportRule` `Set-TransportRule` | `Enable-TransportRule` `Disable-TransportRule` `Remove-TransportRule` `New-JournalRule` `New-InboundConnector` `New-OutboundConnector` `Set-OutboundConnector` `Set-RemoteDomain` |
| [Open a mailbox to someone](https://learn.microsoft.com/en-us/powershell/module/exchange/add-mailboxpermission) | Microsoft 365 audit log | job, 2 | `Add-MailboxPermission` | `Add-RecipientPermission` `Add-MailboxFolderPermission` `Set-MailboxFolderPermission` `Set-Mailbox` `AddFolderPermissions` `ModifyFolderPermissions` `Add-RoleGroupMember` `New-ManagementRoleAssignment` |
| [Blind the audit log](https://learn.microsoft.com/en-us/powershell/module/exchange/set-adminauditlogconfig) | Microsoft 365 audit log | job, 2 | `Set-AdminAuditLogConfig` `Set-MailboxAuditBypassAssociation` | `Set-Mailbox` `Set-OrganizationConfig` `Remove-UnifiedAuditLogRetentionPolicy` |
| [Weaken mail protection](https://learn.microsoft.com/en-us/powershell/module/exchange/) | Microsoft 365 audit log | job, 2 | `Disable-AntiPhishRule` `Disable-SafeLinksRule` `Disable-SafeAttachmentRule` `Disable-MalwareFilterRule` | `Remove-AntiPhishRule` `Remove-AntiPhishPolicy` `Remove-SafeLinksRule` `Remove-SafeLinksPolicy` `Remove-SafeAttachmentRule` `Remove-SafeAttachmentPolicy` `Remove-MalwareFilterRule` `Remove-MalwareFilterPolicy` `Set-HostedContentFilterPolicy` `Set-HostedConnectionFilterPolicy` `Set-DkimSigningConfig` `New-TenantAllowBlockListItems` |
| [Delete mail](https://learn.microsoft.com/en-us/purview/audit-mailboxes) | Microsoft 365 audit log | job, 2 | `HardDelete` `SoftDelete` | `MoveToDeletedItems` `Remove-MailboxExportRequest` `New-ComplianceSearchAction` |
| [Send mail as someone else](https://learn.microsoft.com/en-us/purview/audit-mailboxes) | Microsoft 365 audit log | job, 2 | `SendAs` `SendOnBehalf` | `Send` |
| [Take files](https://learn.microsoft.com/en-us/purview/audit-log-activities). A sync client logs FileSyncDownloadedFull | Microsoft 365 audit log | job, 2 | `FileDownloaded` | `FileSyncDownloadedFull` `FileSyncDownloadedPartial` `FileAccessed` `FileCopied` `FilePreviewed` `FileAccessedExtended` |
| [Share files outside](https://learn.microsoft.com/en-us/purview/audit-log-activities) | Microsoft 365 audit log | job, 2 | `AnonymousLinkCreated` `SharingInvitationCreated` | `SecureLinkCreated` `AddedToSecureLink` `CompanyLinkCreated` `SharingSet` `AnonymousLinkUpdated` `AddedToGroup` |
| [Run a command on a machine](https://learn.microsoft.com/en-us/azure/role-based-access-control/resource-provider-operations) | Azure activity log | job, 2 | `Microsoft.Compute/virtualMachines/runCommand/action` | `Microsoft.Compute/virtualMachines/runCommands/write` `Microsoft.Compute/virtualMachines/extensions/write` `Microsoft.Compute/virtualMachineScaleSets/virtualMachines/runCommand/action` `Microsoft.Compute/virtualMachineScaleSets/extensions/write` `Microsoft.HybridCompute/machines/extensions/write` `Microsoft.HybridCompute/machines/runCommands/write` `Microsoft.SerialConsole/serialPorts/connect/action` `Microsoft.Automation/automationAccounts/jobs/write` |
| [Give a role](https://learn.microsoft.com/en-us/azure/role-based-access-control/resource-provider-operations) | Azure activity log | job, 2 | `Microsoft.Authorization/roleAssignments/write` | `Microsoft.Authorization/elevateAccess/Action` `Microsoft.Authorization/roleDefinitions/write` `Microsoft.Authorization/roleEligibilityScheduleRequests/write` `Microsoft.Authorization/roleAssignmentScheduleRequests/write` |
| [Read storage keys](https://learn.microsoft.com/en-us/azure/role-based-access-control/resource-provider-operations) | Azure activity log | job, 2 | `Microsoft.Storage/storageAccounts/listKeys/action` | `Microsoft.Storage/storageAccounts/regenerateKey/action` `Microsoft.Storage/storageAccounts/listAccountSas/action` `Microsoft.Storage/storageAccounts/listServiceSas/action` |
| [Blind Azure](https://learn.microsoft.com/en-us/azure/role-based-access-control/resource-provider-operations) | Azure activity log | job, 2 | `Microsoft.Insights/diagnosticSettings/delete` | `Microsoft.Insights/diagnosticSettings/write` `Microsoft.Network/networkWatchers/flowLogs/delete` `Microsoft.Network/networkWatchers/delete` `Microsoft.OperationalInsights/workspaces/delete` `Microsoft.EventHub/namespaces/eventhubs/delete` `Microsoft.EventHub/namespaces/delete` |
| [Take a disk](https://learn.microsoft.com/en-us/azure/role-based-access-control/resource-provider-operations) | Azure activity log | job, 2 | `Microsoft.Compute/disks/beginGetAccess/action` | `Microsoft.Compute/snapshots/beginGetAccess/action` `Microsoft.Compute/snapshots/write` `Microsoft.Compute/restorePointCollections/restorePoints/retrieveSasUris/action` |
| [Read a vault](https://learn.microsoft.com/en-us/azure/key-vault/general/logging) | Key Vault log | job, 2 | `SecretGet` `KeyGet` `CertificateGet` | `SecretList` `KeyList` `CertificateList` `VaultGet` `SecretBackup` `KeyBackup` `SecretListVersions` `KeyDecrypt` `KeyUnwrap` |
| [Get a service account's credential](https://cloud.google.com/logging/docs/audit/services) | Google Cloud audit log | job, 2 | `google.iam.admin.v1.CreateServiceAccountKey` | `google.iam.admin.v1.UploadServiceAccountKey` `GenerateAccessToken` `GenerateIdToken` `SignBlob` `SignJwt` |
| [Give a role](https://cloud.google.com/logging/docs/audit/services) | Google Cloud audit log | job, 2 | `SetIamPolicy` | `google.iam.admin.v1.CreateRole` `google.iam.admin.v1.UpdateRole` `google.iam.admin.v1.SetIAMPolicy` |
| [Change the firewall](https://cloud.google.com/logging/docs/audit/services). The version at the front changes: v1, beta, alpha. Match the end | Google Cloud audit log | same, 1 | `v1.compute.firewalls.insert` `v1.compute.firewalls.patch` | `beta.compute.firewalls.insert` `v1.compute.firewalls.update` `v1.compute.firewallPolicies.addRule` `v1.compute.firewallPolicies.patchRule` `v1.compute.networkFirewallPolicies.addRule` `google.appengine.v1.Firewall.CreateIngressRule` |
| [Blind Google Cloud](https://cloud.google.com/logging/docs/audit/services) | Google Cloud audit log | job, 2 | `google.logging.v2.ConfigServiceV2.DeleteSink` `google.logging.v2.ConfigServiceV2.UpdateSink` | `google.logging.v2.ConfigServiceV2.DeleteBucket` `google.logging.v2.ConfigServiceV2.UpdateBucket` `google.logging.v2.ConfigServiceV2.CreateExclusion` `google.logging.v2.ConfigServiceV2.UpdateExclusion` `google.logging.v2.LoggingServiceV2.DeleteLog` |
| [Write an object](https://kubernetes.io/docs/reference/access-authn-authz/authorization/). kubectl apply sends a patch when the object exists | Kubernetes audit log | Look up | `create` `update` `patch` | `deletecollection` |
| [Read objects](https://kubernetes.io/docs/reference/access-authn-authz/authorization/). A list or a watch returns every secret in full | Kubernetes audit log | Look up | `get` `list` | `watch` |
| [Get into a pod](https://kubernetes.io/docs/reference/access-authn-authz/authorization/) | Kubernetes audit log | job, 2 | `pods/exec` `pods/attach` | `pods/portforward` `pods/ephemeralcontainers` `nodes/proxy` `pods/proxy` |
| [Start a pod](https://kubernetes.io/docs/reference/access-authn-authz/authorization/). Each of these creates pods | Kubernetes audit log | job, 2 | `pods` `deployments` | `daemonsets` `statefulsets` `replicasets` `jobs` `cronjobs` `replicationcontrollers` |
| [Give rights](https://kubernetes.io/docs/reference/access-authn-authz/authorization/) | Kubernetes audit log | job, 2 | `rolebindings` `clusterrolebindings` | `roles` `clusterroles` `serviceaccounts/token` |
| [Take code](https://docs.github.com/en/organizations/keeping-your-organization-secure/managing-security-settings-for-your-organization/audit-log-events-for-your-organization) | GitHub audit log | job, 2 | `git.clone` | `git.fetch` `repo.download_zip` `repo.create` `private_repository_forking.enable` |
| [Change a sign-on policy](https://developer.okta.com/docs/reference/api/event-types/) | Okta system log | job, 2 | `application.policy.sign_on.update` `application.policy.sign_on.rule.delete` | `policy.rule.update` `policy.rule.delete` `policy.rule.deactivate` `policy.lifecycle.deactivate` `policy.lifecycle.delete` `application.policy.sign_on.deny_access` |
| [Give admin rights](https://developer.okta.com/docs/reference/api/event-types/) | Okta system log | job, 2 | `user.account.privilege.grant` | `group.privilege.grant` `iam.resourceset.bindings.add` `app.oauth2.client.privilege.grant` |
| [Remove a factor](https://developer.okta.com/docs/reference/api/event-types/) | Okta system log | job, 2 | `user.mfa.factor.deactivate` `user.mfa.factor.reset_all` | `user.mfa.factor.suspend` `system.mfa.factor.deactivate` `user.mfa.factor.update` |
| [Install a service](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-4697). 7045 is in System and 4697 in Security | Windows event log | Look up | `7045` `4697` | none |
| [Create or change a task](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-4698). 4702 is an update. 106 and 140 are in the TaskScheduler log | Windows event log | job, 2 | `4698` | `4702` `4700` `106` `140` |
| [Remove a task](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-4699) | Windows event log | job, 2 | `4699` | `4701` `141` `142` |
| [Open an object](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-4663) | Windows event log | job, 2 | `4656` `4663` | `4658` `4661` `4662` |
| [Add a member to a group](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/audit-security-group-management). Global, local and universal groups each have their own number. The second row is for distribution groups | Windows event log | same, 1 | `4728` `4732` `4756` | `4746` `4751` `4761` |
| [Create a group](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/audit-security-group-management) | Windows event log | same, 1 | `4727` `4731` `4754` | `4744` `4749` `4759` |
| [Set a password](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-4724). 4723 is a user's own change and 4724 a reset | Windows event log | job, 2 | `4723` `4724` | `4738` |
| [Clear a log](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-1102). 1102 is for the Security log and 104 for the others | Windows event log | same, 1 | `1102` `104` | `517` |
| [Fail to sign in](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-4625). Kerberos and NTLM failures on a domain controller have numbers of their own | Windows event log | job, 2 | `4625` | `4771` `4776` `4768` |
| [Use someone else's credentials](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-4648) | Windows event log | job, 2 | `4648` | `4624` |
| [Add a firewall rule](https://learn.microsoft.com/windows/security/operating-system-security/network-security/windows-firewall/). 2071 and 2097 are the same event on Windows 11 | Windows event log | same, 1 | `2004` | `2071` `2097` `4946` |
| [Reach a share](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-5145) | Windows event log | job, 2 | `5140` `5145` | none |
| [Change a directory object](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-5136) | Windows event log | job, 2 | `5136` | `5137` `5138` `5139` `5141` |
| [Start a process](https://learn.microsoft.com/sysinternals/downloads/sysmon). 1 is Sysmon's | Windows event log | Look up | `4688` `1` | none |
| [Reach into another process](https://learn.microsoft.com/sysinternals/downloads/sysmon). Sysmon: remote thread, process access and process tampering | Windows event log | job, 2 | `8` `10` | `25` |
| [Change the registry](https://learn.microsoft.com/sysinternals/downloads/sysmon). Sysmon: key created, value set, renamed | Windows event log | job, 2 | `12` `13` | `14` `4657` |
| [Subscribe to WMI](https://learn.microsoft.com/sysinternals/downloads/sysmon) | Windows event log | job, 2 | `19` `20` `21` | `5861` |
| [Blocked by AppLocker](https://learn.microsoft.com/windows/security/application-security/application-control/app-control-for-business/applocker/using-event-viewer-with-applocker) | Windows event log | same, 1 | `8004` `8007` | `8003` `8006` `8022` `8025` |
| [Defender found something](https://learn.microsoft.com/defender-endpoint/troubleshoot-microsoft-defender-antivirus) | Windows event log | job, 2 | `1116` | `1117` `1006` `1007` `1015` `1118` `1119` |
| [Defender switched off](https://learn.microsoft.com/defender-endpoint/troubleshoot-microsoft-defender-antivirus) | Windows event log | job, 2 | `5001` | `5004` `5007` `5010` `5012` `5013` |
| [Sign in by remote desktop](https://learn.microsoft.com/windows-server/remote/remote-desktop-services/) | Windows event log | job, 2 | `21` `25` | `1149` `22` `24` `4778` `4779` `4624` |
| [Ask for a ticket](https://learn.microsoft.com/en-us/previous-versions/windows/it-pro/windows-10/security/threat-protection/auditing/event-4769) | Windows event log | job, 2 | `4768` `4769` | `4770` |

### A.4 Places and file types

| Set | System | When | Core | Also known |
|---|---|---|---|---|
| [Script files](https://attack.mitre.org/techniques/T1059/) | Windows | job, 3 | `.vbs` `.js` `.hta` `.bat` `.cmd` `.ps1` `.wsf` | `.vbe` `.jse` `.wsh` `.sct` `.psm1` `.psd1` `.py` `.pyw` `.msh` `.msh1` `.msh2` `.cpl` `.reg` `.scf` `.url` |
| [Programs and libraries](https://learn.microsoft.com/windows/win32/debug/pe-format). All are PE files | Windows | Look up | `.exe` `.dll` `.scr` `.com` | `.pif` `.cpl` `.ocx` `.sys` `.drv` `.ax` `.efi` `.mui` `.tsp` `.acm` |
| [Archives](https://attack.mitre.org/techniques/T1560/) | any system | job, 2 | `.zip` `.rar` `.7z` | `.tar` `.gz` `.tgz` `.bz2` `.xz` `.cab` `.arj` `.lzh` `.ace` `.zst` `.z` `.iso` `.img` `.uue` `.wim` |
| [Disk images](https://attack.mitre.org/techniques/T1553/005/). Files inside do not always keep the mark of the web | any system | job, 2 | `.iso` `.img` | `.vhd` `.vhdx` `.dmg` `.wim` `.vmdk` |
| [Office files with macros](https://learn.microsoft.com/office/compatibility/office-file-format-reference) | Windows | job, 2 | `.docm` `.xlsm` `.pptm` | `.dotm` `.xltm` `.potm` `.xlsb` `.xlam` `.ppam` `.ppsm` `.sldm` `.doc` `.xls` `.ppt` `.xll` `.wll` `.rtf` `.accde` `.mde` `.slk` `.iqy` |
| [Web shells, by server](https://attack.mitre.org/techniques/T1505/003/) | any system | job, 3 | `.php` `.jsp` `.asp` `.aspx` | `.phtml` `.php3` `.php4` `.php5` `.php7` `.phar` `.inc` `.jspx` `.jspf` `.jsw` `.jsv` `.war` `.ashx` `.asmx` `.ascx` `.asax` `.cshtml` `.vbhtml` `.soap` `.cfm` `.cgi` `.pl` |
| [Files that open something else](https://attack.mitre.org/techniques/T1204/002/) | Windows | job, 2 | `.lnk` `.url` | `.scf` `.library-ms` `.searchconnector-ms` `.search-ms` `.website` `.pif` `.settingcontent-ms` `.rdp` |
| [Keys and certificates](https://attack.mitre.org/techniques/T1552/004/) | any system | job, 3 | `.pem` `.pfx` `.key` | `.p12` `.ppk` `.jks` `.keystore` `.kdbx` `.crt` `.cer` `.der` `.p7b` `.gpg` `.asc` `.ovpn` `.rdg` |
| [Memory dumps](https://attack.mitre.org/techniques/T1003/001/) | Windows | job, 2 | `.dmp` | `.mdmp` `.hdmp` `.dump` |
| [Databases](https://attack.mitre.org/techniques/T1486/) | any system | job, 2 | `.mdf` `.bak` `.sql` | `.ldf` `.ndf` `.dbf` `.mdb` `.accdb` `.sqlite` `.db` `.ora` `.myd` `.ibd` `.edb` `.dmp` |
| [Places anyone can write to](https://refspecs.linuxfoundation.org/FHS_3.0/fhs/index.html) | Linux | job, 2 | `/tmp/` `/var/tmp/` `/dev/shm/` | `/run/user/` `/run/shm/` `/var/run/` `/run/` `/var/lock/` `/run/lock/` `/var/crash/` `/dev/mqueue/` `/var/spool/cron/` `/home/` |
| [Places anyone can write to](https://developer.apple.com/library/archive/documentation/FileManagement/Conceptual/FileSystemProgrammingGuide/). /tmp is a link to /private/tmp. Agents log the second | macOS | job, 2 | `/tmp/` `/private/tmp/` `/Users/Shared/` | `/var/tmp/` `/private/var/tmp/` `/var/folders/` `/private/var/folders/` `/Library/Caches/` `/Volumes/` |
| [Places a user can write to](https://github.com/api0cradle/UltimateAppLockerByPassList). The Windows folders in the second list are writable by any user by default | Windows | job, 3 | `\Temp\` `\Users\Public\` `\AppData\` `\ProgramData\` | `\Downloads\` `\Desktop\` `\Documents\` `\PerfLogs\` `\$Recycle.Bin\` `\Windows\Tasks\` `\Windows\Tracing\` `\Windows\System32\Tasks\` `\Windows\System32\spool\drivers\color\` `\Windows\System32\spool\PRINTERS\` `\Windows\System32\spool\SERVERS\` `\Windows\System32\Microsoft\Crypto\RSA\MachineKeys\` `\Windows\Registration\CRMLog\` `\Windows\System32\Com\dmp\` `\Windows\SysWOW64\Tasks\` `\Windows\SysWOW64\Com\dmp\` `\Windows\debug\WIA\` `\Intel\` `\Users\Default\` `\Music\` `\Pictures\` `\Videos\` `\Contacts\` `\Favorites\` |
| [Places programs live](https://refspecs.linuxfoundation.org/FHS_3.0/fhs/index.html) | Linux | Look up | `/usr/bin/` `/bin/` `/usr/sbin/` `/sbin/` | `/usr/local/bin/` `/usr/local/sbin/` `/opt/` `/snap/bin/` `/usr/libexec/` `/home/linuxbrew/.linuxbrew/bin/` `/nix/store/` |
| [Places programs live](https://docs.brew.sh/Installation). Homebrew moved to /opt/homebrew on Apple silicon | macOS | Look up | `/usr/bin/` `/bin/` `/usr/local/bin/` | `/opt/homebrew/bin/` `/opt/homebrew/Cellar/` `/usr/sbin/` `/sbin/` `/opt/local/bin/` `/nix/store/` |
| [Windows program folders](https://learn.microsoft.com/windows/win32/winprog64/file-system-redirector). A 32-bit program sees Sysnative | Windows | Look up | `\Windows\System32\` `\Windows\SysWOW64\` | `\Windows\Sysnative\` `\Windows\WinSxS\` `\Windows\SysArm32\` `\Windows\SyChpe32\` |
| [Program Files](https://learn.microsoft.com/windows/win32/winprog64/wow64-implementation-details) | Windows | Look up | `\Program Files\` `\Program Files (x86)\` | `\Program Files (Arm)\` `\ProgramW6432\` `\PROGRA~1\` `\PROGRA~2\` |
| [Cron files](https://attack.mitre.org/techniques/T1053/003/) | Linux | job, 2 | `/etc/crontab` `/etc/cron.d/` `/var/spool/cron/` | `/etc/cron.hourly/` `/etc/cron.daily/` `/etc/cron.weekly/` `/etc/cron.monthly/` `/var/spool/cron/crontabs/` `/etc/anacrontab` `/var/spool/anacron/` `/var/spool/cron/atjobs/` `/var/spool/at/` `/etc/cron.allow` `/etc/cron.deny` |
| [systemd units](https://www.freedesktop.org/software/systemd/man/latest/systemd.unit.html) | Linux | job, 2 | `/etc/systemd/system/` `/usr/lib/systemd/system/` `/lib/systemd/system/` | `/usr/local/lib/systemd/system/` `/run/systemd/system/` `/run/systemd/generator/` `/etc/systemd/user/` `/usr/lib/systemd/user/` `/usr/local/lib/systemd/user/` `/home/*/.config/systemd/user/` `/home/*/.local/share/systemd/user/` `/root/.config/systemd/user/` `/root/.local/share/systemd/user/` `/etc/systemd/system-generators/` `/usr/lib/systemd/system-generators/` `/usr/local/lib/systemd/system-generators/` |
| [Shell start files](https://www.gnu.org/software/bash/manual/html_node/Bash-Startup-Files.html) | Linux | job, 2 | `.bashrc` `.bash_profile` `.profile` | `.bash_login` `.bash_logout` `.bash_aliases` `.zshrc` `.zshenv` `.zprofile` `.zlogin` `.zlogout` `.kshrc` `.cshrc` `.tcshrc` `.login` `config.fish` `/etc/profile` `/etc/profile.d/` `/etc/bashrc` `/etc/bash.bashrc` `/etc/zsh/` `/etc/zshrc` `/etc/environment` |
| [Other files that start programs](https://attack.mitre.org/techniques/T1546/) | Linux | job, 2 | `/etc/rc.local` `/etc/init.d/` `/etc/rc.d/` | `/etc/ld.so.preload` `/etc/inittab` `/etc/xdg/autostart/` `/.config/autostart/` `/etc/udev/rules.d/` `/usr/lib/udev/rules.d/` `/etc/update-motd.d/` `/etc/modules` `/etc/modules-load.d/` `/etc/modprobe.d/` `/etc/NetworkManager/dispatcher.d/` `/etc/apt/apt.conf.d/` `/etc/dnf/plugins/` `/usr/lib/python3/dist-packages/` `/etc/dracut.conf.d/` `/etc/initramfs-tools/` `/etc/dbus-1/system.d/` `/etc/polkit-1/rules.d/` `/etc/pam.d/` `/etc/git/hooks/` |
| [Agents and daemons](https://support.apple.com/guide/terminal/script-management-with-launchd-apdc6c1077b-5d5d-4d35-9c19-60f2397b2369/mac) | macOS | job, 2 | `/Library/LaunchAgents/` `/Library/LaunchDaemons/` | `/System/Library/LaunchAgents/` `/System/Library/LaunchDaemons/` `/Users/*/Library/LaunchAgents/` `/Library/StartupItems/` `/Library/Security/SecurityAgentPlugins/` `/etc/periodic/` `/etc/emond.d/` `/Library/Preferences/com.apple.loginitems.plist` |
| [Startup folders](https://attack.mitre.org/techniques/T1547/001/) | Windows | job, 2 | `\Start Menu\Programs\Startup\` `\StartUp\` | `\ProgramData\Microsoft\Windows\Start Menu\Programs\Startup\` `\AppData\Roaming\Microsoft\Windows\Start Menu\Programs\Startup\` |
| [Run keys](https://learn.microsoft.com/windows/win32/setupapi/run-and-runonce-registry-keys) | Windows | job, 2 | `\CurrentVersion\Run` `\CurrentVersion\RunOnce` | `\CurrentVersion\RunOnceEx` `\CurrentVersion\RunServices` `\CurrentVersion\RunServicesOnce` `\Policies\Explorer\Run` `\Wow6432Node\Microsoft\Windows\CurrentVersion\Run` `\Wow6432Node\Microsoft\Windows\CurrentVersion\RunOnce` `\Terminal Server\Install\Software\Microsoft\Windows\CurrentVersion\Run` `\Windows NT\CurrentVersion\Windows\Load` `\Windows NT\CurrentVersion\Windows\Run` |
| [Other keys read at logon](https://learn.microsoft.com/sysinternals/downloads/autoruns) | Windows | job, 2 | `\Winlogon\Shell` `\Winlogon\Userinit` | `\Winlogon\Notify` `\Winlogon\Taskman` `\Winlogon\GPExtensions` `\Winlogon\VmApplet` `\Environment\UserInitMprLogonScript` `\Active Setup\Installed Components` `\Windows\AppInit_DLLs` `\Session Manager\BootExecute` `\Session Manager\AppCertDlls` `\Control\Lsa\Security Packages` `\Control\Lsa\Authentication Packages` `\Control\Lsa\Notification Packages` `\Control Panel\Desktop\SCRNSAVE.EXE` `\Command Processor\AutoRun` `\Image File Execution Options` `\SilentProcessExit` `\Print\Monitors` `\Print\Environments` `\W32Time\TimeProviders` `\NetSh` `\Explorer\ShellServiceObjects` `\ShellServiceObjectDelayLoad` `\Explorer\SharedTaskScheduler` `\Explorer\Browser Helper Objects` `\AppCompatFlags\Custom` `\AppCompatFlags\InstalledSDB` |
| [The machine hive](https://learn.microsoft.com/windows/win32/sysinfo/registry-key-object-manager). One hive, spelled as the agent likes | Windows | Look up | `HKLM` `\REGISTRY\MACHINE` | `HKEY_LOCAL_MACHINE` `MACHINE` |
| [The user hive](https://learn.microsoft.com/windows/win32/sysinfo/registry-key-object-manager). HKCU is a view of HKEY_USERS\&lt;SID&gt;. Agents log the second | Windows | Look up | `HKCU` `HKEY_USERS` | `HKEY_CURRENT_USER` `HKU` `\REGISTRY\USER` `USER` |
| [Control sets](https://learn.microsoft.com/windows-hardware/drivers/install/hklm-system-currentcontrolset-control-registry-tree). Agents often log ControlSet001 | Windows | Look up | `\CurrentControlSet\` | `\ControlSet001\` `\ControlSet002\` |
| [Libraries that write a dump](https://learn.microsoft.com/windows/win32/api/minidumpapiset/nf-minidumpapiset-minidumpwritedump) | Windows | job, 2 | `dbghelp.dll` `dbgcore.dll` | `comsvcs.dll` `faultrep.dll` `dbgeng.dll` |
| [The PowerShell engine](https://learn.microsoft.com/powershell/scripting/developer/hosting/windows-powershell-host-quickstart) | Windows | job, 2 | `System.Management.Automation.dll` `System.Management.Automation.ni.dll` | none |
| [The task scheduler interface](https://learn.microsoft.com/windows/win32/taskschd/task-scheduler-start-page) | Windows | job, 2 | `taskschd.dll` | `mstask.dll` `taskcomp.dll` |
| [Browser passwords](https://attack.mitre.org/techniques/T1555/003/) | any system | job, 2 | `Login Data` `logins.json` | `key4.db` `key3.db` `cookies.sqlite` `Cookies` `Local State` `Web Data` `signons.sqlite` `Login Data For Account` |
| [Password files](https://attack.mitre.org/techniques/T1003/008/) | Linux | job, 2 | `/etc/shadow` `/etc/passwd` | `/etc/gshadow` `/etc/shadow-` `/etc/passwd-` `/etc/security/opasswd` `/etc/master.passwd` `/run/shadow` `/var/backups/shadow.bak` |
| [Who may become root](https://attack.mitre.org/techniques/T1548/003/) | Linux | job, 2 | `/etc/sudoers` | `/etc/sudoers.d/` `/etc/doas.conf` `/etc/polkit-1/` `/etc/pam.d/` `/etc/group` |
| [Cloud keys on disk](https://attack.mitre.org/techniques/T1552/001/) | any system | job, 2 | `/.aws/credentials` `/.kube/config` `/.azure/` | `/.aws/config` `/.config/gcloud/` `/.docker/config.json` `/.config/gh/hosts.yml` `/.git-credentials` `/.netrc` `/.npmrc` `/.pypirc` `/.terraform.d/credentials.tfrc.json` `/.oci/config` `/.config/doctl/config.yaml` `/.vault-token` `/.ssh/` |
| [SSH keys](https://man.openbsd.org/ssh-keygen) | any system | job, 2 | `id_rsa` `id_ed25519` | `id_ecdsa` `id_dsa` `id_ed25519_sk` `id_ecdsa_sk` `identity` `/etc/ssh/ssh_host_` |
| [Files that let an SSH key in](https://man.openbsd.org/sshd) | any system | job, 2 | `authorized_keys` `authorized_keys2` | `/etc/ssh/sshd_config` `/etc/ssh/sshd_config.d/` `.ssh/rc` `/etc/ssh/sshrc` |
| [Password stores](https://attack.mitre.org/techniques/T1003/) | Windows | job, 2 | `ntds.dit` `\config\SAM` `\config\SECURITY` | `\config\SYSTEM` `\RegBack\SAM` `\RegBack\SYSTEM` `\Microsoft\Credentials\` `\Microsoft\Protect\` `\Microsoft\Vault\` `\repair\SAM` `\Panther\unattend.xml` `\Sysprep\unattend.xml` `\Policies\*\Groups.xml` |
| [Logs worth wiping](https://attack.mitre.org/techniques/T1070/002/) | Linux | job, 2 | `/var/log/wtmp` `/var/log/auth.log` `/var/log/syslog` | `/var/log/btmp` `/var/log/lastlog` `/var/run/utmp` `/run/utmp` `/var/log/secure` `/var/log/messages` `/var/log/audit/` `/var/log/journal/` `/run/log/journal/` `/var/log/cron` `.bash_history` `.zsh_history` |
| [Cloud metadata address](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/instancedata-data-retrieval.html) | any system | job, 2 | `169.254.169.254` | `fd00:ec2::254` `169.254.170.2` `169.254.170.23` `fd00:ec2::23` `metadata.google.internal` `metadata.goog` `168.63.129.16` `100.100.100.200` `2852039166` `0xa9fea9fe` `0251.0376.0251.0376` |
| [Remote access ports](https://www.iana.org/assignments/service-names-port-numbers/) | any system | Look up | `22` `3389` `5985` | `5986` `23` `445` `135` `5900` `5800` `2222` `3388` `47001` |
| [Addresses that are not the internet](https://www.iana.org/assignments/iana-ipv4-special-registry/). A rule that means outside addresses should name the IPv6 ranges too | any system | Look up | `10.0.0.0/8` `172.16.0.0/12` `192.168.0.0/16` | `127.0.0.0/8` `169.254.0.0/16` `100.64.0.0/10` `192.0.0.0/24` `192.0.2.0/24` `198.18.0.0/15` `198.51.100.0/24` `203.0.113.0/24` `224.0.0.0/4` `240.0.0.0/4` `::1` `fe80::/10` `fc00::/7` `ff00::/8` `2001:db8::/32` |

### A.5 Spellings

PowerShell accepts five characters before an option: a hyphen, an en dash (U+2013), an em dash (U+2014), a
horizontal bar (U+2015) and a slash. It also accepts every shortened form below.

| Option | Forms |
|---|---|
| `-encodedcommand` | `e` `en` `enc` `enco` `encod` `encode` `encoded` `encodedc` `encodedco` `encodedcom` `encodedcomm` `encodedcomma` `encodedcomman` `encodedcommand` `ec` |
| `-encodedarguments` | `encodeda` `encodedar` `encodedarg` `encodedargu` `encodedargum` `encodedargume` `encodedargumen` `encodedargument` `encodedarguments` `ea` |
| `-command` | `c` `co` `com` `comm` `comma` `comman` `command` |
| `-commandwithargs` | `commandwithargs` `cwa` |
| `-executionpolicy` | `ex` `exe` `exec` `execu` `execut` `executi` `executio` `execution` `executionp` `executionpo` `executionpol` `executionpoli` `executionpolic` `executionpolicy` `ep` |
| `-file` | `f` `fi` `fil` `file` |
| `-windowstyle` | `w` `wi` `win` `wind` `windo` `window` `windows` `windowst` `windowsty` `windowstyl` `windowstyle` |
| `-noprofile` | `nop` `nopr` `nopro` `noprof` `noprofi` `noprofil` `noprofile` |
| `-noninteractive` | `noni` `nonin` `nonint` `noninte` `noninter` `nonintera` `noninterac` `noninteract` `noninteracti` `noninteractiv` `noninteractive` |
| `-noexit` | `noe` `noex` `noexi` `noexit` |
| `-nologo` | `nol` `nolo` `nolog` `nologo` |
| `-inputformat` | `inp` `inpu` `input` `inputf` `inputfo` `inputfor` `inputform` `inputforma` `inputformat` `if` |
| `-outputformat` | `o` `ou` `out` `outp` `outpu` `output` `outputf` `outputfo` `outputfor` `outputform` `outputforma` `outputformat` `of` |
| `-version` | `v` `ve` `ver` `vers` `versi` `versio` `version` |
| `-sta` | `sta` |
| `-mta` | `mta` |
| `-configurationname` | `config` `configu` `configur` `configura` `configurat` `configurati` `configuratio` `configuration` `configurationn` `configurationna` `configurationnam` `configurationname` |
| `-configurationfile` | `configurationfile` |
| `-custompipename` | `cus` `cust` `custo` `custom` `customp` `custompi` `custompip` `custompipe` `custompipen` `custompipena` `custompipenam` `custompipename` |
| `-workingdirectory` | `wo` `wor` `work` `worki` `workin` `working` `workingd` `workingdi` `workingdir` `workingdire` `workingdirec` `workingdirect` `workingdirecto` `workingdirector` `workingdirectory` `wd` |
| `-settingsfile` | `settings` `settingsf` `settingsfi` `settingsfil` `settingsfile` |
| `-interactive` | `i` `in` `int` `inte` `inter` `intera` `interac` `interact` `interacti` `interactiv` `interactive` |
| `-login` | `l` `lo` `log` `logi` `login` |
| `-help` | `h` `he` `hel` `help` |

| PowerShell command | Aliases |
|---|---|
| `Add-Content` | `ac` |
| `Clear-Content` | `clc` |
| `Clear-History` | `clhy` |
| `Clear-Host` | `clear` `cls` |
| `Clear-Item` | `cli` |
| `Clear-ItemProperty` | `clp` |
| `Clear-Variable` | `clv` |
| `Compare-Object` | `compare` `diff` |
| `Connect-PSSession` | `cnsn` |
| `Convert-Path` | `cvpa` |
| `Copy-Item` | `copy` `cp` `cpi` |
| `Copy-ItemProperty` | `cpp` |
| `Disable-PSBreakpoint` | `dbp` |
| `Disconnect-PSSession` | `dnsn` |
| `Enable-PSBreakpoint` | `ebp` |
| `Enter-PSSession` | `etsn` |
| `Exit-PSSession` | `exsn` |
| `Export-Alias` | `epal` |
| `Export-Csv` | `epcsv` |
| `Export-PSSession` | `epsn` |
| `ForEach-Object` | `%` `foreach` |
| `Format-Custom` | `fc` |
| `Format-List` | `fl` |
| `Format-Table` | `ft` |
| `Format-Wide` | `fw` |
| `Get-Alias` | `gal` |
| `Get-ChildItem` | `dir` `gci` `ls` |
| `Get-Command` | `gcm` |
| `Get-Content` | `cat` `gc` `type` |
| `Get-Error` | `gerr` |
| `Get-History` | `ghy` `h` `history` |
| `Get-Item` | `gi` |
| `Get-ItemProperty` | `gp` |
| `Get-ItemPropertyValue` | `gpv` |
| `Get-Job` | `gjb` |
| `Get-Location` | `gl` `pwd` |
| `Get-Member` | `gm` |
| `Get-Module` | `gmo` |
| `Get-PSBreakpoint` | `gbp` |
| `Get-PSCallStack` | `gcs` |
| `Get-PSDrive` | `gdr` |
| `Get-PSSession` | `gsn` |
| `Get-Process` | `gps` `ps` |
| `Get-Service` | `gsv` |
| `Get-Unique` | `gu` |
| `Get-Variable` | `gv` |
| `Get-WmiObject` | `gwmi` |
| `Group-Object` | `group` |
| `Import-Alias` | `ipal` |
| `Import-Csv` | `ipcsv` |
| `Import-Module` | `ipmo` |
| `Import-PSSession` | `ipsn` |
| `Invoke-Command` | `icm` |
| `Invoke-Expression` | `iex` |
| `Invoke-History` | `ihy` `r` |
| `Invoke-Item` | `ii` |
| `Invoke-RestMethod` | `irm` |
| `Invoke-WMIMethod` | `iwmi` |
| `Invoke-WebRequest` | `curl` `iwr` `wget` |
| `Measure-Object` | `measure` |
| `Move-Item` | `mi` `move` `mv` |
| `Move-ItemProperty` | `mp` |
| `New-Alias` | `nal` |
| `New-Item` | `ni` |
| `New-Module` | `nmo` |
| `New-PSDrive` | `mount` `ndr` |
| `New-PSSession` | `nsn` |
| `New-PSSessionConfigurationFile` | `npssc` |
| `New-Variable` | `nv` |
| `Out-GridView` | `ogv` |
| `Out-Host` | `oh` |
| `Pop-Location` | `popd` |
| `Push-Location` | `pushd` |
| `Receive-Job` | `rcjb` |
| `Receive-PSSession` | `rcsn` |
| `Remove-Item` | `del` `erase` `rd` `ri` `rm` `rmdir` |
| `Remove-ItemProperty` | `rp` |
| `Remove-Job` | `rjb` |
| `Remove-Module` | `rmo` |
| `Remove-PSBreakpoint` | `rbp` |
| `Remove-PSDrive` | `rdr` |
| `Remove-PSSession` | `rsn` |
| `Remove-Variable` | `rv` |
| `Remove-WMIObject` | `rwmi` |
| `Rename-Item` | `ren` `rni` |
| `Rename-ItemProperty` | `rnp` |
| `Resolve-Path` | `rvpa` |
| `Resume-Job` | `rujb` |
| `Select-Object` | `select` |
| `Select-String` | `sls` |
| `Set-Alias` | `sal` |
| `Set-Content` | `sc` |
| `Set-Item` | `si` |
| `Set-ItemProperty` | `sp` |
| `Set-Location` | `cd` `chdir` `sl` |
| `Set-PSBreakpoint` | `sbp` |
| `Set-Variable` | `set` `sv` |
| `Set-WMIInstance` | `swmi` |
| `Show-Command` | `shcm` |
| `Sort-Object` | `sort` |
| `Start-Job` | `sajb` |
| `Start-Process` | `saps` `start` |
| `Start-Service` | `sasv` |
| `Start-Sleep` | `sleep` |
| `Stop-Job` | `spjb` |
| `Stop-Process` | `kill` `spps` |
| `Stop-Service` | `spsv` |
| `Suspend-Job` | `sujb` |
| `Tee-Object` | `tee` |
| `Trace-Command` | `trcm` |
| `Wait-Job` | `wjb` |
| `Where-Object` | `?` `where` |
| `Write-Output` | `echo` `write` |
| `help` | `man` |
| `mkdir` | `md` |
| `powershell_ise.exe` | `ise` |

| Tool | To | Forms |
|---|---|---|
| [certutil](https://learn.microsoft.com/windows-server/administration/windows-commands/certutil) | fetch a file. Takes / and - alike | `-urlcache -f` `-verifyctl -f` `-URL` `/urlcache` |
| [certutil](https://learn.microsoft.com/windows-server/administration/windows-commands/certutil) | decode | `-decode` `-decodehex` `/decode` |
| [bitsadmin](https://learn.microsoft.com/windows-server/administration/windows-commands/bitsadmin) | fetch a file. A job can be built in steps, with no /transfer | `/transfer` `/addfile` `/create` `/SetNotifyCmdLine` |
| [schtasks](https://learn.microsoft.com/windows-server/administration/windows-commands/schtasks) | create a task | `/create` `/change` `/run` `-create` |
| [reg](https://learn.microsoft.com/windows-server/administration/windows-commands/reg) | write a value | `add` `import` `restore` `load` `copy` |
| [net](https://learn.microsoft.com/windows-server/administration/windows-commands/net-user) | work with users and groups. net accepts /add and /ad | `user` `localgroup` `group` `accounts` |
| [netsh](https://learn.microsoft.com/windows-server/administration/windows-commands/netsh-advfirewall) | change the firewall | `advfirewall firewall` `firewall` `advfirewall set` `interface portproxy` |
| [sc](https://learn.microsoft.com/windows-server/administration/windows-commands/sc-config) | change a service | `create` `config` `failure` `sdset` `start` `stop` |
| [vssadmin](https://learn.microsoft.com/windows-server/administration/windows-commands/vssadmin) | lose shadow copies. Shrinking the storage deletes them too | `delete shadows` `resize shadowstorage` |
| [wmic](https://learn.microsoft.com/windows/win32/wmisdk/wmic) | start or stop a process. wmic also takes /node and /format | `process call create` `process delete` `process terminate` |
| [rundll32](https://learn.microsoft.com/windows-server/administration/windows-commands/rundll32) | name a function. An export can be called by its number | `name` `#number` |
| [regsvr32](https://learn.microsoft.com/windows-server/administration/windows-commands/regsvr32) | run a script. Takes / and - alike | `/i:` `/n` `/u` `/s` `-i:` |
| [wevtutil](https://learn.microsoft.com/windows-server/administration/windows-commands/wevtutil) | clear a log | `cl` `clear-log` |
| [wevtutil](https://learn.microsoft.com/windows-server/administration/windows-commands/wevtutil) | switch a log off | `sl` `set-log` |
| [wevtutil](https://learn.microsoft.com/windows-server/administration/windows-commands/wevtutil) | read a log | `qe` `query-events` `epl` `export-log` |
| [fsutil](https://learn.microsoft.com/windows-server/administration/windows-commands/fsutil-usn) | delete the journal | `usn deletejournal` |
| [curl](https://curl.se/docs/manpage.html) | save to a file. -o can stand inside a group: -sLo. Long options can be shortened | `-o` `--output` `-O` `--remote-name` `-J` `> file` |
| [curl](https://curl.se/docs/manpage.html) | send data | `-d` `--data` `--data-binary` `--data-raw` `--data-urlencode` `--json` `-F` `--form` `-T` `--upload-file` |
| [curl](https://curl.se/docs/manpage.html) | ignore certificates | `-k` `--insecure` `--proxy-insecure` |
| [curl](https://curl.se/docs/manpage.html) | use a proxy | `-x` `--proxy` `--socks5` `--socks5-hostname` `--socks4` `--socks4a` `--preproxy` |
| [wget](https://www.gnu.org/software/wget/manual/wget.html) | save to a file | `-O` `--output-document` `-P` `--directory-prefix` `-i` `--input-file` |
| [wget](https://www.gnu.org/software/wget/manual/wget.html) | send data | `--post-data` `--post-file` `--body-data` `--body-file` |
| [nc](https://nmap.org/ncat/guide/ncat-exec.html) | start a program. The OpenBSD version has neither. A named pipe does the same job | `-e` `-c` `--exec` `--sh-exec` `--lua-exec` |
| [base64](https://man7.org/linux/man-pages/man1/base64.1.html) | decode. -D is macOS | `-d` `--decode` `-D` `-di` |
| [tar](https://man7.org/linux/man-pages/man1/tar.1.html) | unpack. The dash is optional | `-x` `x` `--extract` `--get` |
| [tar](https://man7.org/linux/man-pages/man1/tar.1.html) | run a command | `--checkpoint-action` `--to-command` `-I` `--use-compress-program` |
| [chmod](https://man7.org/linux/man-pages/man1/chmod.1.html) | make executable | `+x` `a+x` `u+x` `755` `0755` `777` `700` `744` `711` |
| [chmod](https://man7.org/linux/man-pages/man1/chmod.1.html) | set the root bit | `u+s` `g+s` `4755` `4777` `2755` `6755` `+s` |
| [chattr](https://man7.org/linux/man-pages/man1/chattr.1.html) | lock a file | `+i` `-i` `=i` `+a` |
| [rm](https://man7.org/linux/man-pages/man1/rm.1.html) | delete everything below | `-rf` `-fr` `-r -f` `-Rf` `--recursive --force` |
| [crontab](https://man7.org/linux/man-pages/man1/crontab.1.html) | install jobs. A list read from input has no -e | `-e` `file` `-` `-r` |
| [useradd](https://man7.org/linux/man-pages/man8/useradd.8.html) | make a second root | `-u 0 -o` `--uid 0 --non-unique` `-ou 0` |
| [history](https://www.gnu.org/software/bash/manual/bash.html) | leave no history | `unset HISTFILE` `HISTFILE=/dev/null` `HISTSIZE=0` `HISTFILESIZE=0` `HISTCONTROL=ignorespace` `history -c` `set +o history` `export HISTFILE=` `ln -sf /dev/null` |
| [ssh](https://man.openbsd.org/ssh) | open a tunnel | `-L` `-R` `-D` `-w` `-J` `-o LocalForward` `-o RemoteForward` `-o DynamicForward` |
| [systemctl](https://man7.org/linux/man-pages/man1/systemctl.1.html) | switch a service off | `stop` `disable` `mask` `kill` `disable --now` |
| [iptables](https://man7.org/linux/man-pages/man8/iptables.8.html) | drop the rules | `-F` `--flush` `-X` `-P INPUT ACCEPT` |
| [docker](https://docs.docker.com/reference/cli/docker/container/run/) | reach the host | `--privileged` `--cap-add` `--pid=host` `--network=host` `--userns=host` `-v /` `--mount` `--device` `--security-opt` |
| [kubectl](https://kubernetes.io/docs/reference/kubectl/) | get into a pod | `exec` `attach` `debug` `cp` `port-forward` `run` |

### A.6 Who writes a field

A name is read together with its table. In `DeviceProcessEvents`, the `InitiatingProcess` columns describe the
parent, and an exclusion on a parent is not reported. In the other `Device` tables they describe the program
itself. `ServiceName` is typed by the attacker in Windows event 7045 and is an account of the directory in 4769.

An exclusion is `exclusion_attacker_controlled` when tests on the first two kinds are enough to satisfy it.
The third kind gives `exclusion_to_review`.

| Schema | Who | Fields |
|---|---|---|
| ECS | The attacker types it | `process.args` `process.command_line` `process.parent.args` `process.parent.command_line` `process.entry_leader.args` `process.env_vars` `process.title` `process.pe.original_file_name` `process.pe.product` `process.pe.company` `process.pe.description` `process.pe.file_version` `file.pe.original_file_name` `dll.pe.original_file_name` `process.Ext.memfd.name` `powershell.file.script_block_text` `registry.data.strings` `registry.value` `user_agent.original` `user_agent.name` `user_agent.version` `user_agent.os.name` `user_agent.device.name` `url.full` `url.original` `url.path` `url.query` `url.domain` `dns.question.name` `dns.question.registered_domain` `destination.domain` `source.domain` `http.request.method` `http.request.referrer` `http.request.body.content` `http.request.headers.authorization` `email.subject` `email.from.address` `email.sender.address` `tls.client.server_name` `winlog.event_data.ServiceName` `winlog.event_data.TaskName` `winlog.event_data.WorkstationName` `aws.cloudtrail.request_parameters` `aws.cloudtrail.flattened.request_parameters.key` `azure.auditlogs.properties.userAgent` `azure.signinlogs.properties.app_display_name` `azure.signinlogs.properties.device_detail.browser` `azure.signinlogs.properties.device_detail.operating_system` `okta.client.user_agent.raw_user_agent` `okta.actor.display_name` `o365.audit.ClientInfoString` `o365.audit.AffectedItems.Subject` `kubernetes.audit.requestURI` `kubernetes.audit.requestObject.spec.containers.image` `kubernetes.audit.userAgent` `aws.eks.audit.requestURI` `aws.eks.audit.requestObject.spec.containers.image` `gcp.audit.labels.command.gke.io/command` `auditd.data.a0` `auditd.data.a1` `auditd.data.a2` `auditd.data.a3` |
| ECS | The attacker picks it by renaming, copying or choosing a folder | `process.executable` `process.name` `process.working_directory` `process.parent.executable` `process.parent.name` `process.Ext.effective_parent.executable` `process.Ext.effective_parent.name` `Effective_process.executable` `process.entry_leader.executable` `process.entry_leader.name` `process.session_leader.name` `process.session_leader.executable` `process.group_leader.name` `process.group_leader.executable` `file.path` `file.name` `file.extension` `file.directory` `file.target_path` `file.Ext.original.name` `file.Ext.original.path` `file.Ext.original.extension` `file.Ext.windows.zone_identifier` `dll.path` `dll.name` `driver.name` `driver.path` `registry.path` `registry.key` `network.application` `winlog.event_data.ImagePath` `winlog.event_data.ServiceFileName` `winlog.event_data.ProcessName` `winlog.event_data.CallerProcessName` `winlog.event_data.TargetImage` `winlog.event_data.CallTrace` |
| ECS | The attacker has it after taking over that account, host or address | `user.id` `user.name` `user.email` `user.domain` `user.effective.id` `user.target.domain` `user.Ext.real.id` `group.id` `group.name` `group.Ext.real.id` `process.user.id` `process.group.id` `process.parent.user.id` `process.parent.group.id` `process.real_user.id` `client.user.email` `client.user.id` `client.ip` `source.ip` `source.address` `source.port` `source.mac` `destination.ip` `destination.port` `destination.address` `host.name` `host.id` `host.ip` `aws.cloudtrail.user_identity.arn` `aws.cloudtrail.user_identity.access_key_id` `aws.cloudtrail.user_identity.session_context.session_issuer.arn` `aws.cloudtrail.resources.arn` `cloud.account.id` `azure.signinlogs.properties.app_id` `azure.signinlogs.properties.user_principal_name` `azure.signinlogs.properties.device_detail.device_id` `azure.signinlogs.properties.app_owner_tenant_id` `azure.graphactivitylogs.properties.service_principal_id` `azure.activitylogs.identity.claims.appid` `azure.platformlogs.identity.claim.appid` `azure.platformlogs.properties.log.user.username` `azure.tenant_id` `o365.audit.UserId` `o365.audit.ApplicationId` `o365.audit.AppId` `o365.audit.ClientAppId` `okta.actor.id` `okta.actor.alternate_id` `okta.authentication_context.external_session_id` `google_workspace.token.client.id` `kubernetes.audit.user.username` `kubernetes.audit.user.groups` `kubernetes.audit.impersonatedUser.username` `kubernetes.audit.sourceIPs` `kubernetes.audit.objectRef.namespace` `aws.eks.audit.user.username` `aws.eks.audit.user.groups` `aws.eks.audit.sourceIPs` `aws.eks.audit.objectRef.namespace` `winlog.event_data.SubjectUserName` `winlog.event_data.SubjectUserSid` `winlog.event_data.SubjectLogonId` `winlog.event_data.TargetUserName` `winlog.event_data.TargetUserSid` |
| ECS | The platform sets it | `event.action` `event.type` `event.category` `event.code` `event.kind` `event.outcome` `event.module` `event.dataset` `event.provider` `event.duration` `data_stream.dataset` `host.os.type` `process.pid` `process.parent.pid` `process.exit_code` `process.args_count` `process.parent.args_count` `process.interactive` `process.parent.interactive` `process.entry_leader.entry_meta.type` `process.hash.sha256` `process.code_signature.trusted` `process.code_signature.status` `process.code_signature.exists` `process.code_signature.subject_name` `process.code_signature.signing_id` `process.code_signature.team_id` `process.parent.code_signature.trusted` `process.parent.code_signature.subject_name` `process.parent.code_signature.team_id` `process.Ext.token.integrity_level_name` `dll.code_signature.trusted` `dll.code_signature.status` `dll.code_signature.subject_name` `dll.hash.sha256` `file.code_signature.status` `file.code_signature.trusted` `file.hash.sha256` `file.size` `source.as.number` `source.as.organization.name` `source.geo.country_iso_code` `source.geo.country_name` `destination.as.number` `destination.as.organization.name` `network.packets` `network.bytes` `network.protocol` `network.transport` `http.response.status_code` `aws.cloudtrail.user_identity.type` `aws.cloudtrail.user_identity.invoked_by` `aws.cloudtrail.event_category` `aws.cloudtrail.session_credential_from_console` `azure.signinlogs.category` `azure.signinlogs.properties.incoming_token_type` `azure.signinlogs.properties.authentication_protocol` `azure.signinlogs.properties.authentication_requirement` `azure.signinlogs.properties.authentication_processing_details` `azure.signinlogs.properties.is_interactive` `azure.signinlogs.properties.resource_id` `azure.signinlogs.properties.risk_state` `azure.signinlogs.properties.risk_level_aggregated` `azure.signinlogs.properties.status.error_code` `azure.signinlogs.properties.device_detail.is_managed` `azure.signinlogs.properties.device_detail.is_compliant` `azure.signinlogs.properties.device_detail.trust_type` `azure.identityprotection.properties.risk_state` `azure.identityprotection.properties.risk_level` `azure.auditlogs.operation_name` `o365.audit.UserType` `okta.outcome.reason` `okta.security_context.is_proxy` `github.actor_is_bot` `gcp.audit.request.metadata.ownerReferences.kind` `kubernetes.audit.verb` `kubernetes.audit.objectRef.resource` `kubernetes.audit.objectRef.subresource` `kubernetes.audit.annotations.authorization_k8s_io/decision` `aws.eks.audit.verb` `aws.eks.audit.objectRef.resource` `aws.eks.audit.objectRef.subresource` `winlog.event_data.IntegrityLevel` `winlog.event_data.Status` `winlog.event_data.GrantedAccess` `winlog.event_data.ObjectClass` `winlog.event_data.TicketOptions` `winlog.event_data.PrivilegeList` `winlog.event_data.CertIssuerName` |
| Sigma and Sysmon | The attacker types it | `CommandLine` `ParentCommandLine` `SourceCommandLine` `ScriptBlockText` `Payload` `ContextInfo` `Details` `NewValue` `OriginalFileName` `Product` `Company` `Description` `FileVersion` `ServiceName` `TaskName` `QueryName` `query` `DestinationHostname` `SourceHostname` `c-uri` `c-useragent` `cs-user-agent` `cs-referer` `cs-host` `cs-method` `cs-uri-query` `cs-cookie` `userAgent` `errorMessage` `Workstation` `WorkstationName` |
| Sigma and Sysmon | The attacker picks it by renaming, copying or choosing a folder | `Image` `ParentImage` `SourceImage` `TargetImage` `SourceParentImage` `ImageLoaded` `TargetFilename` `SourceFilename` `CurrentDirectory` `TargetObject` `PipeName` `ProcessName` `ParentProcessName` `NewProcessName` `CallingProcess` `Application` `ApplicationPath` `ModifyingApplication` `ImagePath` `ServiceFileName` `ObjectName` `RelativeTargetName` `ShareName` `FileNameBuffer` `ProcessNameBuffer` `CallTrace` `StartFunction` `StartModule` `exe` `RemoteName` `LocalName` |
| Sigma and Sysmon | The attacker has it after taking over that account, host or address | `User` `SourceUser` `TargetUser` `ParentUser` `SubjectUserName` `SubjectUserSid` `SubjectDomainName` `SubjectLogonId` `TargetUserName` `TargetUserSid` `TargetLogonId` `TargetServerName` `LogonId` `AccountName` `UserName` `ModifyingUser` `IpAddress` `IpPort` `SourceIp` `SourcePort` `DestinationIp` `DestinationPort` `ClientAddress` `RemoteAddress` `ServerAddress` `Computer` `sourceIPAddress` `userIdentity.arn` `actor.alternateId` |
| Sigma and Sysmon | The platform sets it | `EventID` `Channel` `Provider_Name` `EventType` `Initiated` `Protocol` `Signed` `Signature` `SignatureStatus` `Hashes` `Imphash` `IntegrityLevel` `GrantedAccess` `AccessMask` `AccessList` `ObjectClass` `ObjectType` `Attributes` `Action` `Status` `SubStatus` `Reason` `LogonType` `AuthenticationPackageName` `TicketEncryptionType` `TicketOptions` `SidHistory` `AllowedToDelegateTo` `CertThumbprint` `PackageFullName` `sc-status` `eventSource` `eventName` `eventType` `errorCode` `userIdentity.type` `responseElements` `QueryResults` `OpNum` |
| Microsoft tables | The attacker types it | `ProcessCommandLine` `CommandLine` `InitiatingProcessCommandLine` `InitiatingProcessParentCommandLine` `ProcessVersionInfoOriginalFileName` `ProcessVersionInfoProductName` `ProcessVersionInfoCompanyName` `InitiatingProcessVersionInfoOriginalFileName` `InitiatingProcessVersionInfoProductName` `InitiatingProcessVersionInfoCompanyName` `UserAgent` `HttpUserAgent` `HttpUserAgentOriginal` `UserAgentOriginal` `RequestURL` `RequestClientApplication` `RemoteUrl` `Url` `DnsQuery` `RegistryValueData` `RegistryValueName` `Subject` `SenderDisplayName` `AppDisplayName` `InitiatedByDisplayName` `AdditionalFields` `Hostname` `SrcHostname` |
| Microsoft tables | The attacker picks it by renaming, copying or choosing a folder | `FileName` `FolderPath` `PreviousFileName` `PreviousFolderPath` `InitiatingProcessFileName` `InitiatingProcessFolderPath` `InitiatingProcessParentFileName` `RegistryKey` `ActingProcessName` `ParentProcessName` `TargetProcessName` `Process` `NewProcessName` `ObjectName` |
| Microsoft tables | The attacker has it after taking over that account, host or address | `AccountName` `AccountUpn` `AccountSid` `AccountDomain` `AccountObjectId` `InitiatingProcessAccountName` `InitiatingProcessAccountSid` `InitiatingProcessAccountUpn` `InitiatingUserPrincipalName` `UserPrincipalName` `UserId` `UserIdentityArn` `UserIdentityUserName` `SessionIssuerUserName` `Caller` `CallerIpAddress` `CallerIPAddress` `ActorUsername` `TargetUsername` `TargetUserName` `SubjectUserName` `SubjectUserSid` `Account` `Computer` `DeviceName` `DeviceId` `IPAddress` `IpAddress` `ClientIP` `ClientIp` `SrcIpAddr` `DstIpAddr` `SrcPortNumber` `DstPortNumber` `SourceIP` `DestinationIP` `DestinationPort` `RemoteIP` `RemotePort` `LocalIP` `SourceIpAddress` `AppId` `ApplicationId` `ServicePrincipalId` `SenderFromAddress` `SenderFromDomain` `RecipientEmailAddress` |
| Microsoft tables | The platform sets it | `ActionType` `OperationName` `OperationNameValue` `Operation` `EventID` `EventName` `EventSource` `EventType` `EventSubType` `ResultType` `ResultDescription` `ResultReason` `Result` `Status` `ActivityStatusValue` `DvcAction` `DeviceAction` `DeliveryAction` `EmailDirection` `LogonType` `AccountType` `UserType` `UserIdentityType` `Category` `Severity` `RiskState` `RiskLevelDuringSignIn` `RiskLevelAggregated` `ConditionalAccessStatus` `AuthenticationRequirement` `IsInteractive` `AutonomousSystemNumber` `Location` `LocationDetails` `Country` `NetworkLocationDetails` `NetworkProtocol` `Protocol` `LoginResult` `SHA1` `SHA256` `MD5` `InitiatingProcessSHA256` `InitiatingProcessSignatureStatus` `InitiatingProcessSignerType` `InitiatingProcessIntegrityLevel` `ProcessIntegrityLevel` `ProcessTokenElevation` `ObjectClass` `ProviderName` `Type` |
| Splunk CIM | The attacker types it | `process` `parent_process` `process_command_line` `original_file_name` `service_name` `registry_value_data` `registry_value_name` `http_user_agent` `http_referrer` `url` `url_domain` `uri_path` `uri_query` `http_method` `query` `userAgent` `subject` `src_nt_host` `message` |
| Splunk CIM | The attacker picks it by renaming, copying or choosing a folder | `process_name` `process_path` `process_exec` `process_current_directory` `parent_process_name` `parent_process_path` `parent_process_exec` `file_name` `file_path` `registry_path` `registry_key_name` `service_path` `service_exec` `loaded_file_path` |
| Splunk CIM | The attacker has it after taking over that account, host or address | `user` `user_id` `src_user` `src_user_id` `dest_user` `src` `src_ip` `src_port` `src_mac` `dest` `dest_ip` `dest_port` `dest_mac` `dvc` `user_agent_id` `src_zone` `sender` `recipient` |
| Splunk CIM | The platform sets it | `action` `status` `status_code` `signature` `signature_id` `vendor_product` `eventtype` `sourcetype` `app` `authentication_method` `signature_version` `process_integrity_level` `process_hash` `file_hash` `dest_category` `src_category` `user_category` `record_type` `reply_code` `bytes_in` `bytes_out` `transport` `direction` `is_interactive` `severity` |
| CrowdStrike Falcon | The attacker types it | `CommandLine` `ParentCommandLine` `GrandparentCommandLine` `GrandParentCommandLine` `CallStackModuleNames` `CommandHistory` `ScriptContent` `ScriptContentName` `HostUrl` `ReferrerUrl` `HttpUrl` `HttpPath` `HttpHost` `HttpRequestHeader` `HttpUserAgent` `UserAgent` `DomainName` `OriginalFilename` `WindowTitle` `RegStringValue` `RegValueName` `ServiceDisplayName` `ServiceDescription` `TaskName` `TaskExecArguments` `TaskAuthor` `WmiQuery` `ClientComputerName` `RemoteHostname` `url.original` `url.path` `user_agent.original` `dns.question.name` `destination.domain` |
| CrowdStrike Falcon | The attacker picks it by renaming, copying or choosing a folder | `FileName` `ImageFileName` `FilePath` `ParentBaseFileName` `ParentImageFileName` `ParentImageFilePath` `GrandParentBaseFileName` `ContextBaseFileName` `ContextImageFileName` `TargetFileName` `TargetFilePath` `SourceFileName` `OriginalFilePath` `ServiceImagePath` `ServiceObjectName` `TaskExecCommand` `RegObjectName` `NamedPipeName` `ScriptingFileName` `process.name` `process.executable` `file.name` `file.path` |
| CrowdStrike Falcon | The attacker has it after taking over that account, host or address | `UserName` `UserPrincipal` `UserSid` `SourceUserName` `SourceAccountName` `SourceAccountUserName` `TargetAccountName` `AccountName` `ComputerName` `hostname` `aid` `RemoteAddressIP4` `RemoteAddressIP6` `RemotePort_decimal` `RemotePort` `RemoteIP` `LocalAddressIP4` `LocalPort` `LocalPort_decimal` `SourceEndpointAddressIP4` `SourceEndpointHostName` `aip` `UserIp` `source.ip` `destination.ip` `user.name` `user.email` `client.ip` |
| CrowdStrike Falcon | The platform sets it | `#event_simpleName` `event_simpleName` `event_platform` `#repo` `#Vendor` `#type` `#event.module` `#event.dataset` `#event.kind` `#event.outcome` `event.action` `event.outcome` `SHA256HashData` `MD5HashData` `SHA1HashData` `SignInfoFlags` `LogonType` `ProductType` `IntegrityLevel` `PatternId` `Severity` `Tactic` `Technique` `ExternalApiType` `RegOperationType` `FirewallRuleId` |
| Google UDM | The attacker types it | `command_line` `network.http.user_agent` `network.http.referral_url` `network.http.method` `target.url` `principal.url` `src.url` `about.url` `network.dns.questions.name` `network.email.subject` `network.email.from` `target.registry.registry_value_data` `target.registry.registry_value_name` `principal.process.file.file_metadata.pe.original_file_name` `target.process.file.file_metadata.pe.original_file_name` `file.exif_info.original_file` `target.hostname` |
| Google UDM | The attacker picks it by renaming, copying or choosing a folder | `process.file.full_path` `process.file.names` `file.full_path` `file.names` `registry.registry_key` `resource.name.pipe` |
| Google UDM | The attacker has it after taking over that account, host or address | `user.userid` `user.user_display_name` `user.email_addresses` `user.windows_sid` `user.product_object_id` `hostname` `asset.hostname` `asset.asset_id` `ip` `port` `principal.hostname` `mac` `ip_geo_artifact.location.country_or_region` `ip_geo_artifact.network.organization_name` `ip_geo_artifact.network.asn` |
| Google UDM | The platform sets it | `metadata.event_type` `metadata.product_event_type` `metadata.product_name` `metadata.vendor_name` `metadata.log_type` `metadata.description` `security_result.action` `security_result.severity` `security_result.rule_name` `security_result.category` `network.http.response_code` `network.direction` `network.ip_protocol` `network.application_protocol` `file.sha256` `file.md5` `file.sha1` `extensions.auth.mechanism` `extensions.auth.type` |
| Falco | The attacker types it | `proc.cmdline` `proc.args` `proc.exeline` `proc.env` `evt.args` `evt.arg.exe` `ct.useragent` `ka.useragent` `ka.uri` `proc.title` |
| Falco | The attacker picks it by renaming, copying or choosing a folder | `proc.name` `proc.exe` `proc.exepath` `proc.cwd` `fd.name` `fd.filename` `fd.directory` `fd.nameraw` `evt.arg.path` `evt.arg.name` `evt.arg.oldpath` `evt.arg.newpath` `evt.arg.linkpath` `evt.arg.target` `evt.arg.filename` |
| Falco | The attacker has it after taking over that account, host or address | `user.name` `user.uid` `user.loginuid` `user.loginname` `group.name` `group.gid` `fd.sip` `fd.cip` `fd.rip` `fd.lip` `fd.sip.name` `fd.sport` `fd.cport` `fd.rport` `container.name` `k8s.pod.name` `k8s.ns.name` `ka.user.name` `ka.sourceips` `ct.user` `ct.user.arn` `ct.srcip` `okta.actor.name` `gcp.user` `gcp.callerIP` `jevt.value[/actor]` |
| Falco | The platform sets it | `evt.type` `evt.dir` `evt.res` `evt.rawres` `fd.type` `fd.typechar` `fd.l4proto` `fd.connected` `container.id` `container.image.repository` `container.image.digest` `container.privileged` `proc.is_exe_upper_layer` `proc.is_exe_writable` `proc.is_exe_from_memfd` `proc.tty` `ka.verb` `ka.target.resource` `ka.target.subresource` `ka.response.code` `ct.name` `ct.src` `ct.error` `ct.user.identitytype` `gcp.methodName` `gcp.serviceName` `github.type` `github.action` `okta.evt.type` |
| Datadog | The attacker types it | `@http.useragent` `@http.url` `@http.url_details.path` `@http.referer` `@process.cmdline` `@process.args` `@userAgent` `@evt.request.userAgent` |
| Datadog | The attacker picks it by renaming, copying or choosing a folder | `@process.executable.path` `@process.executable.name` `@process.name` `@file.path` `@file.name` |
| Datadog | The attacker has it after taking over that account, host or address | `@usr.id` `@usr.name` `@usr.email` `@network.client.ip` `host` `@userIdentity.arn` |
| Datadog | The platform sets it | `source` `service` `status` `@evt.name` `@evt.outcome` `@evt.category` `@http.status_code` `@http.method` |
| SentinelOne | The attacker types it | `src.process.cmdline` `tgt.process.cmdline` `url.address` `event.dns.request` `cmdScript.content` `task.name` |
| SentinelOne | The attacker picks it by renaming, copying or choosing a folder | `src.process.name` `src.process.image.path` `tgt.process.name` `tgt.process.image.path` `tgt.file.path` `registry.keyPath` |
| SentinelOne | The attacker has it after taking over that account, host or address | `src.process.user` `endpoint.name` `src.ip.address` `dst.ip.address` `dst.port.number` |
| SentinelOne | The platform sets it | `event.type` `event.category` `endpoint.os` `src.process.verifiedStatus` `tgt.file.sha256` `src.process.publisher` |
| Exabeam | The attacker types it | `process_command_line` `url` `user_agent` `subject` `query` `domain` `web_domain` |
| Exabeam | The attacker picks it by renaming, copying or choosing a folder | `process_name` `process_path` `file_name` `file_path` `registry_path` `parent_process_name` |
| Exabeam | The attacker has it after taking over that account, host or address | `user` `src_ip` `dest_ip` `src_host` `dest_host` |
| Exabeam | The platform sets it | `activity_type` `outcome` `vendor` `product` `event_code` `method` `http_response_code` |

| Field | Note |
|---|---|
| `process.pe.original_file_name` | Set by whoever builds the file. A renamed system program keeps it. |
| `process.name` | process.executable with a protected folder is harder to borrow. |
| `process.executable` | Holder if the folder needs admin rights, for example `C:\Windows\System32`. |
| `source.ip` | An address behind a shared proxy or cloud is available to anyone. |
| `process.code_signature.subject_name` | Only with process.code_signature.trusted. A signer’s name alone can be made up. |
| `source.as.organization.name` | A cloud provider’s network is open to every customer of it. |
| `aws.cloudtrail.user_identity.invoked_by` | Set by AWS when a service makes the call. |
| `cs-user-agent` | Free text. |
| `app` | Depends on the add-on. |
| `AppDisplayName` | Anyone can register an application under any name. AppId is the one to use. |
| `azure.signinlogs.properties.app_display_name` | Anyone can register an application under any name. app_id is the one to use. |
| `file.path` | Holder if the folder needs admin rights. |
