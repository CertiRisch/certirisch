#!/usr/bin/env python3
"""Scratch cleanup report, dry run only (lead, 2026-12-20, standing cleanup rules 1 and 4).

    python3 scripts/scratch_report.py [--scratch DIR] [--repo DIR] [--stale-only] [--warn-above N]

Lists, never deletes:
  - stale merged worktrees: a worktree of REPO (default this repository) whose HEAD is in origin/main,
    with no uncommitted or untracked changes (ignored files such as .lake aside), untouched for more
    than a day, and no process with its working directory inside;
  - self-test temp dirs (SCRATCH/test_*, SCRATCH/test-*) older than 3 days (scripts/scratch_sweep.sh
    removes those);
  - the disk's use, from `df -Pk SCRATCH`.
Every listed path is also searched for in REPO's tracked files and in SCRATCH's scripts and data files
(*.sh, *.py, *.json, *.mjs, one directory down; .lake, .git and node_modules skipped): a referenced path
is marked "skip (referenced by ...)" (lead, 2026-12-20, after a removed worktree's node_modules was in
use). Removal is a separate step with the lead's approval (rule 4), or `git worktree remove` on merge
(rule 1, CLAUDE.md rule 23).

--stale-only: print only the number of stale merged worktrees and their paths (pre-flight's warning).
--warn-above N: with --stale-only, print a WARNING line when there are more than N (exit 0 either way).
Exit 0; 2 on a setup error (no git, REPO not a repository).
Self-test: scripts/test_scratch_report.sh.
"""
import argparse, os, re, subprocess, sys, time
from pathlib import Path

DAY = 86400


def git(repo, *a):
    r = subprocess.run(["git", "-C", str(repo), *a], capture_output=True, text=True)
    return r.returncode, r.stdout.strip()


def busy_dirs():
    out = set()
    for p in os.listdir("/proc"):
        if p.isdigit():
            try: out.add(os.readlink(f"/proc/{p}/cwd"))
            except OSError: pass
    return out


def inside(c, d):
    return c == d or c.startswith(d.rstrip("/") + "/")


def stale_worktrees(repo, now):
    rc, out = git(repo, "worktree", "list", "--porcelain")
    if rc: sys.exit(f"scratch_report: {repo} is not a git repository")
    main_wt = None; res = []; cwds = busy_dirs()
    for block in out.split("\n\n"):
        d = dict(l.split(" ", 1) if " " in l else (l, "") for l in block.splitlines())
        w = d.get("worktree")
        if not w: continue
        if main_wt is None: main_wt = w; continue          # the main checkout itself
        head = d.get("HEAD", "")
        if not os.path.isdir(w) or not head: continue
        if subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", head, "origin/main"]).returncode:
            continue
        if git(w, "status", "--porcelain")[1]: continue
        if now - os.path.getmtime(w) <= DAY: continue
        if any(inside(c, w) for c in cwds): continue
        res.append((w, d.get("branch", "detached").replace("refs/heads/", "")))
    return res


def test_dirs(scratch, now):
    res = []
    for p in sorted(Path(scratch).glob("test[_-]*")):
        if p.is_dir() and now - p.stat().st_mtime > 3 * DAY: res.append(str(p))
    return res


def references(path, repo, scratch):
    # the path as scripts and docs write it: absolute, with ~ for $HOME, or as scratch/<relative path>
    home = os.path.expanduser("~")
    pats = {path}
    if inside(path, home): pats.add("~/" + os.path.relpath(path, home))
    if inside(path, scratch): pats.add("scratch/" + os.path.relpath(path, scratch))
    hits = []
    for pat in sorted(pats):
        rc, out = git(repo, "grep", "-l", "-F", pat)
        hits += [l for l in out.splitlines() if l][:3]
    files = []
    for ext in ("sh", "py", "json", "mjs"):
        files += Path(scratch).glob(f"*.{ext}"); files += Path(scratch).glob(f"*/*.{ext}")
    for f in files:
        if inside(str(f), path) or any(x in f.parts for x in (".lake", ".git", "node_modules")): continue
        try:
            t = f.read_text(errors="replace")
            if any(pat in t for pat in pats): hits.append(str(f))
        except OSError: pass
        if len(hits) >= 6: break
    return hits


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scratch", default=os.path.expanduser("~/scratch"))
    ap.add_argument("--repo", default=str(Path(__file__).resolve().parent.parent))
    ap.add_argument("--stale-only", action="store_true")
    ap.add_argument("--warn-above", type=int, default=None)
    a = ap.parse_args()
    now = time.time()
    stale = stale_worktrees(a.repo, now)
    if a.stale_only:
        print(f"stale merged worktrees: {len(stale)}")
        for w, b in stale: print(f"  {w} [{b}]")
        if a.warn_above is not None and len(stale) > a.warn_above:
            print(f"WARNING: {len(stale)} stale merged worktrees (more than {a.warn_above}): remove each with "
                  "`git worktree remove PATH` once nothing references it (CLAUDE.md rule 23)")
        return 0
    st = os.statvfs(a.scratch); used = 1 - st.f_bavail / st.f_blocks
    print(f"# Scratch cleanup report (dry run), {time.strftime('%Y-%m-%d %H:%M')}")
    print(f"disk: {used:.0%} used, {st.f_bavail * st.f_frsize / 2**30:.0f} GiB free ({a.scratch})")
    print(f"\n## Stale merged worktrees ({len(stale)})")
    for w, b in stale:
        r = references(w, a.repo, a.scratch)
        print(f"- {w} [{b}]" + (f"  skip (referenced by {', '.join(r)})" if r else ""))
    td = test_dirs(a.scratch, now)
    print(f"\n## Self-test temp dirs older than 3 days ({len(td)}; scripts/scratch_sweep.sh removes these)")
    for p in td: print(f"- {p}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
