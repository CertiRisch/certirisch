"""Self-test of scripts/extract_subagent_report.py (run: python3 scripts/test_extract_subagent_report.py).

Positive controls and negative controls (CLAUDE.md rules 9, 9b): format errors on every
deviation from the transcript format the script accepts (it must fail loudly, never guess),
forged handbacks (a handback quoted in a tool result or in user text, one never delivered),
and copies that differ from the message (one character, truncation, appended text, a
whitespace change). Fixtures in ~/scratch/test_extract_subagent_report/ (rule 8).
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "extract_subagent_report.py"
WORK = Path(os.path.expanduser("~/scratch/test_extract_subagent_report"))

REPORT = "# Review: X\n\n## Verdict\n\nFine.\n\n- a\n- b\n\n## What I did not check\n\n- c"


def asst(*content):
    return {"type": "assistant", "message": {"role": "assistant", "content": list(content)}}


def user(*content):
    return {"type": "user", "message": {"role": "user", "content": list(content)}}


def use(name, inp, uid="u1"):
    return {"type": "tool_use", "id": uid, "name": name, "input": inp}


def res(text='{"success":true,"message":"Report delivered to your caller."}', uid="u1",
        err=None):
    b = {"type": "tool_result", "tool_use_id": uid,
         "content": [{"type": "text", "text": text}]}
    if err is not None:
        b["is_error"] = err
    return b


def honest(msg=REPORT, extra=()):
    return [
        {"type": "api-request"},
        user({"type": "text", "text": "brief"}),
        asst({"type": "thinking", "thinking": ""}),
        asst(use("Write", {"file_path": "/x/REPORT.md", "content": msg}, "w1")),
        user(res("<tool_use_error>Subagents should return findings as text</tool_use_error>",
                 "w1", True)),
        {"type": "attachment"},
        asst(use("SubagentHandback", {"message": msg})),
        user(res()),
        *extra,
    ]


def write(name, entries, meta={"finished": True}, raw=None):
    d = WORK / name.replace(" ", "_")
    d.mkdir(parents=True, exist_ok=True)
    t = d / "agent-x.jsonl"
    t.write_text(raw if raw is not None else
                 "".join(json.dumps(e) + "\n" for e in entries), encoding="utf-8")
    if meta is not None:
        (d / "agent-x.meta.json").write_text(json.dumps(meta), encoding="utf-8")
    return t


def note(name, body):
    p = WORK / name.replace(" ", "_") / "note.md"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(body, encoding="utf-8")
    return p


def run(*args):
    r = subprocess.run([sys.executable, "-I", str(SCRIPT), *map(str, args)],
                       capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr


NOTE_OK = "# Review note\n\n- header\n\n---\n\n" + REPORT + "\n\n---\n\n## Resolutions\n\n- M-1\n"


def main():
    shutil.rmtree(WORK, ignore_errors=True)
    WORK.mkdir(parents=True)
    fails = []
    npos = nneg = 0

    def check(name, got, want, extra=""):
        if got != want:
            fails.append(f"{name}: exit {got}, expected {want} {extra}")

    # --- positive controls
    t = write("honest", honest())
    rc, out, err = run(t)
    check("honest extract", rc, 0, err)
    if out != REPORT + "\n":
        fails.append("honest extract: wrong text")
    npos += 1
    rc, out, err = run(t, "--compare", note("honest", NOTE_OK))
    check("honest compare", rc, 0, out + err); npos += 1
    rc, out, err = run(t, "--compare", note("honest", NOTE_OK), "--lines", "7:18")
    check("honest compare --lines", rc, 0, out + err); npos += 1
    o = WORK / "honest" / "REPORT.md"
    rc, _, err = run(t, "-o", o)
    check("honest -o", rc, 0, err)
    if o.read_text() != REPORT + "\n":
        fails.append("honest -o: wrong file")
    npos += 1
    # trailing text after the handback: accepted, with a warning naming it
    t = write("late text", honest(extra=[{"type": "user", "message": {"content": "notice"}},
                                         asst({"type": "text", "text": "late reply"})]))
    rc, out, err = run(t)
    check("late text", rc, 0, err)
    if out != REPORT + "\n" or "after the handback" not in err:
        fails.append("late text: report changed or no warning")
    npos += 1
    # the copy may end at a resolutions heading instead of a rule
    for name, head in (("resolutions heading", "## Resolutions"),
                       ("resolutions heading with note", "## Resolutions (main session)")):
        rc, out, err = run(t, "--compare", note(name, NOTE_OK.replace("\n---\n\n## Resolutions",
                                                                    "\n" + head)))
        check(name, rc, 0, out + err); npos += 1
    # a data-flow-records entry as the harness wrote it (2026-12-07, an S2b-P sub-agent's
    # transcript, line 7): accepted, report unchanged
    DF = {"type": "data-flow-records", "v": 1, "sessionId": "daa56d29-21f7-43d6-9478-eeebbf2125fb",
          "agentId": "acffb65f3d6576aa1", "records": []}
    t = write("data flow", honest()[:2] + [DF] + honest()[2:])
    rc, out, err = run(t)
    check("data-flow-records entry", rc, 0, err)
    if out != REPORT + "\n":
        fails.append("data-flow-records entry: report changed")
    npos += 1
    # entries with records, one per shape seen (2026-12-24): accepted, report unchanged
    ART = {"tool_name": "Artifact", "event_id": "event_1", "touched": {"kind": "artifact", "id": None,
                                                                        "action": "read"}}
    WEB = {"tool_name": "WebFetch", "tool_use_id": "toolu_1", "web": [[1, 0, 1]]}
    SRV = {"event_id": "event_2", "mcp_tool_name": "(skill list)",
           "server": {"type": "claude_ai_connector", "id": "f688f3fc", "directory_id": None}}
    UNK = {"event_id": "event_3", "server": {"type": "unknown"}}
    for name, e in [("artifact and web records", dict(DF, records=[ART, WEB])),
                    ("server records, snapshot", dict(DF, records=[SRV, UNK], snapshot=True))]:
        t = write("data flow records", honest()[:2] + [e] + honest()[2:])
        rc, out, err = run(t)
        check(name, rc, 0, err)
        if out != REPORT + "\n":
            fails.append(name + ": report changed")
        npos += 1
    # a message that ends in a newline compares equal to the same note
    t = write("msg newline", honest(REPORT + "\n"))
    rc, out, err = run(t, "--compare", note("msg newline", NOTE_OK))
    check("message with final newline", rc, 0, out + err); npos += 1

    # --- format errors (exit 2): fail loudly on an unexpected transcript
    H = honest()
    bad = [
        ("empty transcript", None, ""),
        ("not JSON", None, json.dumps(H[0]) + "\n{oops\n"),
        ("blank line", None, json.dumps(H[0]) + "\n\n" + json.dumps(H[1]) + "\n"),
        ("entry is a list", None, "[1, 2]\n"),
        ("unknown entry type", H + [{"type": "summary"}], None),
        ("data-flow-records with records", H + [dict(DF, records=[{"x": 1}])], None),
        # forgeries: a seen shape with a message, an extra key or a wrong type somewhere
        ("record with an extra key", H + [dict(DF, records=[dict(ART, message=REPORT)])], None),
        ("record with a long string", H + [dict(DF, records=[dict(WEB, tool_name="x" * 201)])], None),
        ("record with a many-line name", H + [dict(DF, records=[dict(SRV, mcp_tool_name=REPORT)])], None),
        ("touched with an extra key", H + [dict(DF, records=[
            dict(ART, touched=dict(ART["touched"], text="x"))])], None),
        ("touched with an id", H + [dict(DF, records=[
            dict(ART, touched=dict(ART["touched"], id={"text": "x"}))])], None),
        ("web with text", H + [dict(DF, records=[dict(WEB, web=[[1, "x"]])])], None),
        ("server with an extra key", H + [dict(DF, records=[
            dict(SRV, server=dict(SRV["server"], text="x"))])], None),
        ("server without a type", H + [dict(DF, records=[dict(UNK, server={"id": "x"})])], None),
        ("second record unknown", H + [dict(DF, records=[ART, {"x": 1}])], None),
        ("records not a list", H + [dict(DF, records={"x": 1})], None),
        ("snapshot with text", H + [dict(DF, snapshot="x")], None),
        ("data-flow-records version 2", H + [dict(DF, v=2)], None),
        ("data-flow-records extra key", H + [dict(DF, content="x")], None),
        ("data-flow-records missing key", H + [{k: v for k, v in DF.items() if k != "agentId"}], None),
        ("entry without type", H + [{"message": {}}], None),
        ("assistant without message", H[:6] + [{"type": "assistant"}] + H[6:], None),
        ("content is a number", H[:6] + [{"type": "user", "message": {"content": 3}}] + H[6:],
         None),
        ("block without type", H[:6] + [asst({"text": "x"})] + H[6:], None),
        ("no handback", H[:6], None),
        ("two handbacks", H + [asst(use("SubagentHandback", {"message": "other"}, "u2")),
                               user(res(uid="u2"))], None),
        ("handback without result", H[:7], None),
        ("handback result is error", H[:7] + [user(res(err=True))], None),
        ("handback not delivered", H[:7] + [user(res('{"success":false}'))], None),
        ("two results", H + [user(res())], None),
        ("result before the call", H[:6] + [user(res()), H[6]], None),
        ("extra input field", H[:6] + [asst(use("SubagentHandback",
                                                {"message": REPORT, "summary": "s"}))] + H[7:],
         None),
        ("renamed input field", H[:6] + [asst(use("SubagentHandback", {"text": REPORT}))]
         + H[7:], None),
        ("empty message", H[:6] + [asst(use("SubagentHandback", {"message": "  \n"}))] + H[7:],
         None),
        ("message not text", H[:6] + [asst(use("SubagentHandback", {"message": ["x"]}))] + H[7:],
         None),
        ("handback without id", H[:6] + [asst({"type": "tool_use", "name": "SubagentHandback",
                                               "input": {"message": REPORT}})] + H[7:], None),
        # forgeries: a handback that the agent did not make
        ("handback quoted in a tool result",
         H[:6] + [user(res(json.dumps(use("SubagentHandback", {"message": REPORT})), "w1"))],
         None),
        ("handback in a user entry", H[:6] + [user(use("SubagentHandback", {"message": REPORT})),
                                              user(res())], None),
    ]
    for name, entries, raw in bad:
        rc, out, err = run(write(name, entries or [], raw=raw))
        check(name, rc, 2, err); nneg += 1
    # meta.json: unfinished, malformed
    rc, _, err = run(write("unfinished agent", H, meta={"finished": False}))
    check("unfinished agent", rc, 2, err); nneg += 1
    rc, _, err = run(write("meta without finished", H, meta={}))
    check("meta without finished", rc, 2, err); nneg += 1
    d = WORK / "bad_meta"; t = write("bad meta", H)
    (t.parent / "agent-x.meta.json").write_text("{oops")
    rc, _, err = run(t)
    check("malformed meta", rc, 2, err); nneg += 1
    rc, _, err = run(WORK / "missing.jsonl")
    check("missing transcript", rc, 2, err); nneg += 1

    # --- copies that differ (exit 1), or that cannot be located (exit 2)
    t = write("cmp", honest())
    differ = [
        ("one character", NOTE_OK.replace("Fine.", "Fine!")),
        ("last line dropped", NOTE_OK.replace("\n- c\n", "\n")),
        ("line dropped mid-report", NOTE_OK.replace("- a\n", "")),
        ("text appended before ---", NOTE_OK.replace("- c\n\n---", "- c\n- d (added)\n\n---")),
        ("text appended after a blank line", NOTE_OK.replace("- c\n\n---",
                                                              "- c\n\nAdded paragraph.\n\n---")),
        ("trailing space", NOTE_OK.replace("- b\n", "- b \n")),
        ("extra blank line inside", NOTE_OK.replace("Fine.\n", "Fine.\n\n")),
        ("heading that only looks like resolutions",
         NOTE_OK.replace("- c\n\n---\n\n## Resolutions", "- c\n\n## Resolutions-ish\n")),
        ("other heading after the copy",
         NOTE_OK.replace("- c\n\n---\n\n## Resolutions", "- c\n\n## Extra finding\n")),
        ("tab for spaces", NOTE_OK.replace("## Verdict", "##\tVerdict")),
    ]
    for name, body in differ:
        rc, out, err = run(t, "--compare", note(name, body))
        check(name, rc, 1, out + err); nneg += 1
    rc, out, err = run(t, "--compare", note("lines off by one", NOTE_OK), "--lines", "8:19")
    check("--lines off by one", rc, 1, out); nneg += 1
    rc, out, err = run(t, "--compare", note("lines short", NOTE_OK), "--lines", "7:17")
    check("--lines one short", rc, 1, out); nneg += 1
    rc, out, err = run(t, "--compare", note("lines long", NOTE_OK), "--lines", "7:19")
    check("--lines one long", rc, 1, out); nneg += 1
    unlocatable = [
        ("first line missing", NOTE_OK.replace("# Review: X\n", "# Review: Y\n")),
        ("first line twice", NOTE_OK + "\n# Review: X\n"),
    ]
    for name, body in unlocatable:
        rc, out, err = run(t, "--compare", note(name, body))
        check(name, rc, 2, out + err); nneg += 1
    rc, out, err = run(t, "--compare", note("lines out of range", NOTE_OK), "--lines", "7:999")
    check("--lines out of range", rc, 2, err); nneg += 1
    rc, out, err = run(t, "--compare", note("bad lines", NOTE_OK), "--lines", "7-19")
    check("--lines malformed", rc, 2, err); nneg += 1
    rc, out, err = run(t, "--compare", WORK / "no-note.md")
    check("missing note", rc, 2, err); nneg += 1

    if fails:
        print("extract_subagent_report.py self-test FAILED:")
        print("\n".join("  " + f for f in fails))
        return 1
    print(f"extract_subagent_report.py self-test passed ({npos} positive, {nneg} negative "
          f"controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
