"""Self-test of scripts/hooks/install_user_hook.py (run: python3 scripts/test_install_user_hook.py).

In a fake home under ~/scratch, with a reference file standing for origin/main's hook script:
  positive: install into an empty home, then --check passes; install into a home whose
    settings.json has other keys and another hook keeps them (and backs the old file up); a second
    install leaves exactly one entry; the installed copy blocks a pattern kill (exit 2) and allows
    `kill 123` (exit 0);
  negative (--check must fail, exit 1): the copy missing; the copy one byte different from the
    reference (a stale copy after main's hook changed); settings.json without the entry; the entry
    duplicated; the entry with `onFailure` changed; settings.json not JSON.
"""

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOL = HERE / "hooks" / "install_user_hook.py"
HOOK = HERE / "hooks" / "no_pattern_kill.py"


def run(*args):
    r = subprocess.run([sys.executable, str(TOOL), *args], capture_output=True, text=True, timeout=60)
    return r.returncode, r.stdout + r.stderr


def main():
    (Path.home() / "scratch").mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_install_user_hook-", dir=Path.home() / "scratch"))
    fails = []

    def expect(name, cond, out=""):
        print(f"{'ok  ' if cond else 'FAIL'} {name}")
        if not cond:
            fails.append(f"{name}\n{out}")

    def home(name):
        h = work / name
        h.mkdir()
        return h

    ref = work / "ref.py"
    ref.write_bytes(HOOK.read_bytes())
    R = ["--ref-file", str(ref)]

    h = home("empty")
    rc, out = run("--home", str(h), *R)
    expect("install into an empty home, check passes", rc == 0 and "settings.json runs it" in out, out)
    rc, out = run("--check", "--home", str(h), *R)
    expect("--check passes after install", rc == 0, out)
    copy = h / ".claude" / "hooks" / "no_pattern_kill.py"
    for cmd, want in (("pkill -f zz-no-such", 2), ("pgrep -f zz-no-such | xargs -r kill", 2),
                      ("git checkout origin/main", 2), ("kill 123", 0)):
        p = subprocess.run([sys.executable, str(copy)], capture_output=True, text=True, input=json.dumps(
            {"tool_name": "Bash", "tool_input": {"command": cmd}}))
        expect(f"the installed copy gives {want} on {cmd!r}", p.returncode == want, p.stderr)

    h = home("existing")
    (h / ".claude").mkdir()
    other = {"matcher": "Edit", "hooks": [{"type": "command", "command": "true"}]}
    (h / ".claude" / "settings.json").write_text(json.dumps(
        {"theme": "dark", "hooks": {"PreToolUse": [other]}}))
    rc, out = run("--home", str(h), *R)
    rc2, out2 = run("--home", str(h), *R)
    s = json.loads((h / ".claude" / "settings.json").read_text())
    pre = s["hooks"]["PreToolUse"]
    expect("install keeps other keys and hooks; a second install adds no duplicate",
           rc == 0 and rc2 == 0 and s.get("theme") == "dark" and other in pre and len(pre) == 2,
           out + out2 + json.dumps(s))
    expect("install backs up the old settings.json",
           len(list((h / ".claude").glob("settings.json.bak-*"))) >= 1)

    def broken(name, mutate, why):
        hb = home(name)
        run("--home", str(hb), *R)
        mutate(hb / ".claude")
        rc, out = run("--check", "--home", str(hb), *R)
        expect(f"--check fails: {why}", rc == 1 and "install_user_hook.py" in out, out)

    def settings_edit(f):
        def m(c):
            p = c / "settings.json"
            p.write_text(json.dumps(f(json.loads(p.read_text()))))
        return m

    broken("missing", lambda c: (c / "hooks" / "no_pattern_kill.py").unlink(), "the copy is missing")
    broken("stale", lambda c: (c / "hooks" / "no_pattern_kill.py").write_bytes(ref.read_bytes() + b"#"),
           "the copy differs by one byte (stale)")
    broken("no-entry", settings_edit(lambda s: {"theme": "dark"}), "settings.json has no entry")
    broken("dup-entry", settings_edit(lambda s: {**s, "hooks": {"PreToolUse": s["hooks"]["PreToolUse"] * 2}}),
           "the entry is duplicated")
    broken("weak-entry", settings_edit(lambda s: json.loads(json.dumps(s).replace('"block"', '"allow"'))),
           "the entry does not block on failure")
    broken("not-json", lambda c: (c / "settings.json").write_text("{"), "settings.json is not JSON")

    if fails:
        print(f"install_user_hook self-test FAILED ({len(fails)}); kept {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print("install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; "
          "6 negative --check controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
