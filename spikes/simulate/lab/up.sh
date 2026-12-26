#!/usr/bin/env bash
# Brings up the lab: Elasticsearch in Docker and three virtual machines under QEMU (no KVM needed).
#   up.sh          everything
#   up.sh vm 2     one machine again, from its clean disk
# linux-lab-01 and linux-lab-02 are the range. srv-prod-01 stands for a production server that is not in it.
set -euo pipefail
L=${LAB:-/home/user/lab}; HERE=$(cd "$(dirname "$0")" && pwd)
NAMES=(- linux-lab-01 linux-lab-02 srv-prod-01)
PASS=${LAB_ES_PASSWORD:-labpass1}

net() {
  ip link show br-lab >/dev/null 2>&1 || { ip link add br-lab type bridge; ip addr add 10.20.0.1/24 dev br-lab; ip link set br-lab up; }
  # Docker drops what a bridge forwards, so the machines could not reach each other.
  iptables -C FORWARD -i br-lab -o br-lab -j ACCEPT 2>/dev/null || iptables -I FORWARD -i br-lab -o br-lab -j ACCEPT
  for i in 1 2 3; do ip link show tap$i >/dev/null 2>&1 || { ip tuntap add tap$i mode tap; ip link set tap$i master br-lab up; }; done
}
prep() {
  mkdir -p "$L"/{img,seed,www}
  [ -f "$L/img/base.img" ] || curl -fL -o "$L/img/base.img" https://cloud-images.ubuntu.com/minimal/releases/noble/release/ubuntu-24.04-minimal-cloudimg-amd64.img
  [ -f "$L/www/auditbeat.deb" ] || curl -fL -o "$L/www/auditbeat.deb" https://artifacts.elastic.co/downloads/beats/auditbeat/auditbeat-9.2.0-amd64.deb
  [ -f "$L/simkey" ] || ssh-keygen -q -t ed25519 -N "" -C simulator -f "$L/simkey"
  : > "$L/known"
  for i in 1 2 3; do
    [ -f "$L/seed/hostkey$i" ] || ssh-keygen -q -t ed25519 -N "" -C "" -f "$L/seed/hostkey$i"
    echo "10.20.0.1$i $(cut -d' ' -f1,2 "$L/seed/hostkey$i.pub")" >> "$L/known"
  done
  echo "host_key of linux-lab-01 and linux-lab-02, for workspace/simulation.toml:"; cut -d' ' -f1,2 "$L/seed/hostkey1.pub" "$L/seed/hostkey2.pub"
}
# The machines fetch Auditbeat from here, and the loader sends its archive here.
www() { curl -s -o /dev/null 10.20.0.1:8080 || (cd "$L/www" && nohup python3 -m http.server 8080 --bind 10.20.0.1 >/dev/null 2>&1 &); }
es() {
  docker inspect es >/dev/null 2>&1 && return
  docker network inspect lab >/dev/null 2>&1 || docker network create lab >/dev/null
  docker run -d --name es --network lab -p 127.0.0.1:9200:9200 -p 10.20.0.1:9200:9200 \
    -e discovery.type=single-node -e xpack.security.http.ssl.enabled=false -e ELASTIC_PASSWORD="$PASS" \
    -e ES_JAVA_OPTS="-Xms1500m -Xmx1500m" docker.elastic.co/elasticsearch/elasticsearch:9.2.0 >/dev/null
  until curl -s -u "elastic:$PASS" localhost:9200 | grep -q cluster_name; do sleep 2; done
  # The time of arrival, which the check for late logs needs.
  curl -s -u "elastic:$PASS" -XPUT localhost:9200/_ingest/pipeline/arrival -H 'content-type: application/json' \
    -d '{"processors":[{"set":{"field":"event.ingested","value":"{{{_ingest.timestamp}}}"}}]}' >/dev/null
}
vm() {
  local n=$1 name=${NAMES[$1]} d=$L/vm$1; mkdir -p "$d"
  [ -f "$d/pid" ] && kill "$(cat "$d/pid")" 2>/dev/null || true
  sed -e "s/@NAME@/$name/g" -e "s/@N@/$n/g" -e "s/@PASS@/$PASS/g" -e "s|@KEY@|$(cat "$L/simkey.pub")|" "$HERE/user-data.yaml" > "$d/user-data"
  python3 - "$d/user-data" "$L/seed/hostkey$n" <<'P'
import sys, json
f, k = sys.argv[1:]; s = open(f).read()
open(f, "w").write(s.replace("@HOSTKEY@", json.dumps(open(k).read())).replace("@HOSTPUB@", json.dumps(open(k + ".pub").read())))
P
  printf 'instance-id: %s\nlocal-hostname: %s\n' "$name" "$name" > "$d/meta-data"
  cat > "$d/network" <<N
version: 2
ethernets: {lab: {match: {macaddress: "52:54:00:20:00:1$n"}, addresses: [10.20.0.1$n/24]}}
N
  cloud-localds -N "$d/network" "$d/seed.iso" "$d/user-data" "$d/meta-data"
  rm -f "$d/disk.qcow2"; qemu-img create -q -f qcow2 -F qcow2 -b "$L/img/base.img" "$d/disk.qcow2" 8G
  qemu-system-x86_64 -name "$name" -m 1024 -smp 1 -accel tcg,thread=multi -cpu max -display none -daemonize \
    -pidfile "$d/pid" -serial "file:$d/console.log" -monitor "unix:$d/mon,server,nowait" \
    -drive "file=$d/disk.qcow2,if=virtio" -drive "file=$d/seed.iso,if=virtio,format=raw,readonly=on" \
    -netdev "tap,id=n,ifname=tap$n,script=no,downscript=no" -device "virtio-net-pci,netdev=n,mac=52:54:00:20:00:1$n"
}
if [ "${1:-}" = vm ]; then vm "$2"; else prep; net; www; es; for i in 1 2 3; do vm $i; done; fi
