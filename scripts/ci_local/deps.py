#!/usr/bin/env python3
"""A local mirror of the pinned Lake dependencies, so gates fetch nothing from GitHub (the lead, 2026-12-18:
gates F1 and U6 failed on GitHub SSL timeouts while Lake cloned the packages).

    deps.py sync MANIFEST SHARED_PACKAGES DEPS_DIR
    deps.py provision MANIFEST DEPS_DIR CLONE

`sync` brings DEPS_DIR/<name> (a checked-out package: its working tree and `.git`, never its `.lake`) to the
revision MANIFEST (lake-manifest.json) pins, for every git package: kept if it already verifies; else copied
(rsync, excluding `.lake`) from SHARED_PACKAGES/<name> (the shared checkout's own Lake clones) if that verifies;
else fetched on the host from the manifest's URL at the pinned revision (the only network access, once per
dependency bump). Prints one line per package and exits 1 if any package could not be brought to its revision
(a fetch failure before compilation: CLAUDE.md rule 12's network re-run).

`provision` copies every package of DEPS_DIR that verifies into CLONE/.lake/packages/<name> (a plain copy:
nothing Lake does in the container can change the mirror) and verifies the copy. Lake then finds each package at
its pinned revision and clones nothing. A package that does not verify is not copied (Lake fetches it as before).
Prints the record line ("from the local mirror (N packages at the manifest's revisions)", or which were left to
Lake and why).

A package verifies when `git rev-parse HEAD` is the manifest's `rev`, `origin`'s URL is the manifest's `url`
(Lake checks both, and re-clones on a mismatch), and its working tree is clean (`git status --porcelain`,
ignoring `.lake`). Self-test: scripts/ci_local/test_deps.sh.
"""

import json
import subprocess
import sys
from pathlib import Path


def git(d, *a, check=False):
    return subprocess.run(["git", "-C", str(d), *a], capture_output=True, text=True, check=check)


def packages(manifest):
    m = json.loads(Path(manifest).read_text())
    return [p for p in m.get("packages", []) if p.get("type") == "git"]


def verify(d, p):
    """None if directory d holds package p at its pinned revision, else the reason."""
    d = Path(d)
    if not (d / ".git").exists():
        return "absent"
    head = git(d, "rev-parse", "HEAD").stdout.strip()
    if head != p["rev"]:
        return f"at {head[:12] or '?'}, not {p['rev'][:12]}"
    url = git(d, "remote", "get-url", "origin").stdout.strip()
    if url != p["url"]:
        return f"origin {url!r}, not {p['url']!r}"
    dirty = [l for l in git(d, "status", "--porcelain", "--untracked-files=no").stdout.splitlines()
             if not l[3:].startswith(".lake")]
    if dirty:
        return f"working tree modified ({len(dirty)} files)"
    return None


def rsync(src, dst):
    Path(dst).mkdir(parents=True, exist_ok=True)
    r = subprocess.run(["rsync", "-a", "--delete", "--exclude=/.lake", f"{src}/", f"{dst}/"],
                       capture_output=True, text=True)
    return r.returncode == 0


def fetch(d, p):
    """Bring d to p's revision from p's URL (network). True on success."""
    d = Path(d)
    if not (d / ".git").exists():
        d.parent.mkdir(parents=True, exist_ok=True)
        r = subprocess.run(["git", "clone", "-q", "--no-checkout", p["url"], str(d)], capture_output=True, text=True)
        if r.returncode != 0:
            return False
    else:
        git(d, "remote", "set-url", "origin", p["url"])
        if git(d, "cat-file", "-e", p["rev"] + "^{commit}").returncode != 0 and \
                git(d, "fetch", "-q", "origin", p["rev"]).returncode != 0 and \
                git(d, "fetch", "-q", "origin").returncode != 0:
            return False
    return git(d, "-c", "advice.detachedHead=false", "checkout", "-q", "--force", p["rev"]).returncode == 0


def sync(manifest, shared, deps):
    bad = 0
    for p in packages(manifest):
        d = Path(deps) / p["name"]
        why = verify(d, p)
        if why is None:
            print(f"deps: {p['name']}: in the mirror at {p['rev'][:12]}")
            continue
        s = Path(shared) / p["name"]
        if verify(s, p) is None and rsync(s, d) and verify(d, p) is None:
            print(f"deps: {p['name']}: copied from {s} at {p['rev'][:12]}")
            continue
        if fetch(d, p) and verify(d, p) is None:
            print(f"deps: {p['name']}: fetched from {p['url']} at {p['rev'][:12]}")
            continue
        print(f"deps: {p['name']}: NOT AVAILABLE at {p['rev'][:12]} ({verify(d, p)}; the fetch failed)")
        bad += 1
    return 1 if bad else 0


def provision(manifest, deps, clone):
    ok, left = [], []
    for p in packages(manifest):
        src = Path(deps) / p["name"]
        why = verify(src, p)
        if why is not None:
            left.append(f"{p['name']} ({why})")
            continue
        dst = Path(clone) / ".lake" / "packages" / p["name"]
        if not rsync(src, dst) or verify(dst, p) is not None:
            left.append(f"{p['name']} (the copy failed)")
            continue
        ok.append(p["name"])
    line = f"from the local mirror ({len(ok)} packages at the manifest's revisions)"
    if left:
        line += "; fetched by lake: " + ", ".join(left)
    print(line)
    return 0


def main():
    a = sys.argv[1:]
    if len(a) == 4 and a[0] == "sync":
        return sync(a[1], a[2], a[3])
    if len(a) == 4 and a[0] == "provision":
        return provision(a[1], a[2], a[3])
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
