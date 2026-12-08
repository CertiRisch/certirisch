"""Sample the host while a ci_local container runs; one TSV row every --every seconds on stdout.

    python3 host_monitor.py CONTAINER_NAME [--every 30]

Waits for the container to start, then samples until its cgroup is gone. Columns:
  time_utc
  host_cores       CPU cores busy on the whole host (/proc/stat, over the interval)
  ci_cores         cores used by the container (its cgroup's cpu.stat usage_usec)
  other_cores      host_cores - ci_cores - light_cores: other sessions and the owner's
                   workloads, without light jobs (the record's "Busy" reads this column)
  other_lean       lean/lake processes outside the container and outside rischlight.slice that
                   used CPU in the interval (idle language servers do not count)
  mem_avail_gb     MemAvailable
  other_used_gb    MemTotal - MemAvailable - the container's anonymous memory (memory.stat
                   anon; not memory.current, which includes its page cache), at least 0
  ci_peak_gb       the container's memory.peak so far (read every 2 s; the last row, written
                   when the container is gone, has only this column)
  light_cores      cores used by light jobs (scripts/heavy_run.sh --light): rischlight.slice's
                   cpu.stat usage_usec; 0 when the slice does not exist (lead, 2026-12-08: "Busy"
                   excludes the light slice, which the record reports on its own line)
Uses only the standard library and /proc, /sys/fs/cgroup (cgroup v2), `podman inspect`.
"""

import argparse
import os
import subprocess
import sys
import time
from datetime import datetime, timezone

CLK = os.sysconf("SC_CLK_TCK")
NCPU = os.cpu_count()
UID = os.getuid()
# RISCH_LIGHT_SLICE_DIR: self-tests only
LIGHT = os.environ.get("RISCH_LIGHT_SLICE_DIR") or \
    f"/sys/fs/cgroup/user.slice/user-{UID}.slice/user@{UID}.service/rischlight.slice"


def light_usec():
    """rischlight.slice's cumulative CPU time in microseconds; 0 if the slice does not exist."""
    try:
        return read_int(f"{LIGHT}/cpu.stat", "usage_usec")
    except (OSError, KeyError, ValueError):
        return 0


def cgroup_dir(name):
    r = subprocess.run(["podman", "inspect", "--format", "{{.State.CgroupPath}}", name],
                       capture_output=True, text=True)
    p = r.stdout.strip()
    return "/sys/fs/cgroup" + p if r.returncode == 0 and p else None


def host_cpu():
    f = [int(x) for x in open("/proc/stat").readline().split()[1:]]
    idle = f[3] + f[4]
    return sum(f) - idle, sum(f)


def meminfo():
    m = {}
    for line in open("/proc/meminfo"):
        k, v = line.split(":")
        m[k] = int(v.split()[0]) * 1024
    return m


def read_int(path, key=None):
    with open(path) as fh:
        if key is None:
            return int(fh.read().split()[0])
        for line in fh:
            k, v = line.split()
            if k == key:
                return int(v)
    raise KeyError(key)


def lean_ticks(scope):
    """{pid: cpu ticks} of lean/lake processes in neither the container's scope nor the light slice."""
    out = {}
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            stat = open(f"/proc/{name}/stat").read()
            comm = stat[stat.index("(") + 1:stat.rindex(")")]
            if comm not in ("lean", "lake"):
                continue
            cgs = open(f"/proc/{name}/cgroup").read()
            if scope in cgs or "/rischlight.slice/" in cgs:
                continue
            fields = stat.rsplit(")", 1)[1].split()
            out[int(name)] = int(fields[11]) + int(fields[12])  # utime + stime
        except (OSError, ValueError):
            continue
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("--every", type=float, default=30)
    a = ap.parse_args()
    cg = None
    for _ in range(600):  # the container starts within seconds; give up after ~20 min
        cg = cgroup_dir(a.name)
        if cg and os.path.isdir(cg):
            break
        time.sleep(2)
    else:
        sys.exit("host_monitor: container never started")
    scope = os.path.basename(cg)
    print("time_utc\thost_cores\tci_cores\tother_cores\tother_lean\tmem_avail_gb\t"
          "other_used_gb\tci_peak_gb\tlight_cores", flush=True)
    try:
        hb0, ht0 = host_cpu()
        cu0 = read_int(f"{cg}/cpu.stat", "usage_usec")
        lt0 = lean_ticks(scope)
        lu0 = light_usec()
        t0 = time.monotonic()
        peak = 0
        while True:
            # memory.peak every 2 s, so a short peak just before the container exits is kept
            end = time.monotonic() + a.every
            while time.monotonic() < end:
                time.sleep(2)
                peak = max(peak, read_int(f"{cg}/memory.peak"))
            hb1, ht1 = host_cpu()
            cu1 = read_int(f"{cg}/cpu.stat", "usage_usec")
            anon = read_int(f"{cg}/memory.stat", "anon")
            lt1 = lean_ticks(scope)
            lu1 = light_usec()
            t1 = time.monotonic()
            host = (hb1 - hb0) / max(ht1 - ht0, 1) * NCPU
            ci = (cu1 - cu0) / 1e6 / (t1 - t0)
            light = max(lu1 - lu0, 0) / 1e6 / (t1 - t0)  # a recreated slice restarts at 0
            active = sum(1 for p, t in lt1.items() if t > lt0.get(p, 0))
            m = meminfo()
            other_used = max(m["MemTotal"] - m["MemAvailable"] - anon, 0)
            g = 1024 ** 3
            print(f"{datetime.now(timezone.utc):%H:%M:%S}\t{host:.1f}\t{ci:.1f}\t"
                  f"{max(host - ci - light, 0):.1f}\t{active}\t{m['MemAvailable'] / g:.0f}\t"
                  f"{other_used / g:.0f}\t{peak / g:.1f}\t{light:.1f}", flush=True)
            hb0, ht0, cu0, lt0, lu0, t0 = hb1, ht1, cu1, lt1, lu1, t1
    except (OSError, KeyError):
        # cgroup gone: the container has exited; a last row with the peak seen since the last one
        print(f"{datetime.now(timezone.utc):%H:%M:%S}\t\t\t\t\t\t\t{peak / 1024 ** 3:.1f}",
              flush=True)


if __name__ == "__main__":
    main()
