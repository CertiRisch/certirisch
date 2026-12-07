"""Extract a sub-agent reviewer's report from its transcript, and diff a copy against it.

CLAUDE.md rule 10: a sub-agent reviewer cannot write REPORT.md (the harness refuses report
files from sub-agents), so its report is its final message, delivered with the
`SubagentHandback` tool. This script takes that message from the agent's transcript JSONL
(`~/.claude/projects/<project>/<session>/subagents/agent-<id>.jsonl`) and either prints it,
saves it (`-o`), or diffs a copy in a review note against it (`--compare`).

    python3 scripts/extract_subagent_report.py TRANSCRIPT [-o REPORT.md]
    python3 scripts/extract_subagent_report.py TRANSCRIPT --compare NOTE [--lines A:B]

Strict by design: anything outside the transcript format seen so far (an unknown entry type,
a malformed line, no handback or more than one, a handback that was not delivered, extra input
fields, an unfinished agent in the `.meta.json` next to the transcript) is a format error,
exit 2. The script never guesses which message is the report.

Comparison: the copy must equal the message line for line. The one tolerated difference is
a single final newline (a file ends in one; the message may not). Without `--lines`, the copy
is located by the message's first line, which must occur exactly once in the note, and the
next non-blank line after the copied block must be `---`, a `## Resolutions` heading (alone or
followed by ` (`), or the end of the file (so text appended to the report inside the verbatim
section is caught). Exit 0 identical, 1 differ
(unified diff printed), 2 format error.

Assistant text sent after the handback (e.g. a reply to a late background notification) is
not part of the report; it is reported on stderr so the reviewer of the copy sees it.

Self-test: scripts/test_extract_subagent_report.py.
"""

import argparse
import difflib
import json
import sys
from pathlib import Path

KNOWN_TYPES = {"assistant", "user", "attachment", "api-request", "api-request-blob",
               "api-request-shape", "data-flow-records"}
# `data-flow-records` (first seen 2026-12-07, an S2b-P sub-agent's transcript): harness metadata,
# `{"type", "v": 1, "sessionId", "agentId", "records": []}`, no message content. Accepted only in
# exactly that shape (these keys, version 1, an empty `records` list): anything else in it has not
# been seen and is a format error until inspected.
DATA_FLOW_KEYS = {"type", "v", "sessionId", "agentId", "records"}
HANDBACK = "SubagentHandback"
DELIVERED = '"success":true'


class FormatError(Exception):
    pass


def load(path):
    path = Path(path)
    if not path.is_file():
        raise FormatError(f"{path}: no such file")
    entries = []
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            raise FormatError(f"{path}:{n}: blank line")
        try:
            e = json.loads(line)
        except json.JSONDecodeError as err:
            raise FormatError(f"{path}:{n}: not JSON ({err})")
        if not isinstance(e, dict):
            raise FormatError(f"{path}:{n}: entry is not an object")
        t = e.get("type")
        if t not in KNOWN_TYPES:
            raise FormatError(f"{path}:{n}: unknown entry type {t!r}")
        if t == "data-flow-records":
            if set(e) != DATA_FLOW_KEYS:
                raise FormatError(f"{path}:{n}: data-flow-records entry with keys {sorted(e)}")
            if e["v"] != 1:
                raise FormatError(f"{path}:{n}: data-flow-records version {e['v']!r}")
            if e["records"] != []:
                raise FormatError(f"{path}:{n}: data-flow-records entry with records (not seen "
                                  "before: inspect them before accepting)")
        if t in ("assistant", "user"):
            m = e.get("message")
            if not isinstance(m, dict) or "content" not in m:
                raise FormatError(f"{path}:{n}: {t} entry without message.content")
            c = m["content"]
            if not isinstance(c, (str, list)):
                raise FormatError(f"{path}:{n}: message.content is neither text nor a list")
            if isinstance(c, list) and not all(isinstance(b, dict) and "type" in b for b in c):
                raise FormatError(f"{path}:{n}: content block without a type")
        entries.append((n, e))
    if not entries:
        raise FormatError(f"{path}: empty transcript")
    return entries


def blocks(e, kind):
    c = e["message"]["content"]
    return [b for b in c if b["type"] == kind] if isinstance(c, list) else []


def result_text(b):
    c = b.get("content")
    if isinstance(c, str):
        return c
    if isinstance(c, list):
        return "".join(x.get("text", "") for x in c if isinstance(x, dict))
    return ""


def extract(path):
    """Return (message, warnings). Raises FormatError."""
    path = Path(path)
    meta = path.with_name(path.name[:-len(".jsonl")] + ".meta.json") \
        if path.name.endswith(".jsonl") else None
    if meta is not None and meta.is_file():
        try:
            m = json.loads(meta.read_text(encoding="utf-8"))
        except json.JSONDecodeError as err:
            raise FormatError(f"{meta}: not JSON ({err})")
        if m.get("finished") is not True:
            raise FormatError(f"{meta}: agent not finished (finished={m.get('finished')!r})")
    entries = load(path)
    uses = [(n, b) for n, e in entries if e["type"] == "assistant"
            for b in blocks(e, "tool_use") if b.get("name") == HANDBACK]
    if not uses:
        raise FormatError(f"{path}: no {HANDBACK} call")
    if len(uses) > 1:
        raise FormatError(f"{path}: {len(uses)} {HANDBACK} calls (lines "
                          f"{', '.join(str(n) for n, _ in uses)}); which is the report is ambiguous")
    n, use = uses[0]
    inp = use.get("input")
    if not isinstance(inp, dict) or set(inp) != {"message"}:
        raise FormatError(f"{path}:{n}: {HANDBACK} input has fields "
                          f"{sorted(inp) if isinstance(inp, dict) else inp!r}, expected ['message']")
    msg = inp["message"]
    if not isinstance(msg, str) or not msg.strip():
        raise FormatError(f"{path}:{n}: {HANDBACK} message is empty or not text")
    uid = use.get("id")
    if not uid:
        raise FormatError(f"{path}:{n}: {HANDBACK} call has no id")
    results = [(m, b) for m, e in entries if e["type"] == "user" and m > n
               for b in blocks(e, "tool_result") if b.get("tool_use_id") == uid]
    if len(results) != 1:
        raise FormatError(f"{path}:{n}: {len(results)} results for the {HANDBACK} call, expected 1")
    m, res = results[0]
    if res.get("is_error") or DELIVERED not in result_text(res).replace(" ", ""):
        raise FormatError(f"{path}:{m}: {HANDBACK} not delivered: {result_text(res)[:200]!r}")
    warnings = [f"{path}:{k}: assistant text after the handback ({len(b.get('text', ''))} chars), "
                f"not part of the report"
                for k, e in entries if e["type"] == "assistant" and k > n
                for b in blocks(e, "text")]
    return msg, warnings


def lines_of(text):
    return text[:-1].split("\n") if text.endswith("\n") else text.split("\n")


def ends_copy(line):
    """A line that may follow the copied report: a rule, or the resolutions heading."""
    return line == "---" or line == "## Resolutions" or line.startswith("## Resolutions (")


def compare(msg, note, span=None):
    """Return (identical, report lines). Raises FormatError."""
    note = Path(note)
    if not note.is_file():
        raise FormatError(f"{note}: no such file")
    want = lines_of(msg)
    have_all = note.read_text(encoding="utf-8").split("\n")
    if span is not None:
        a, b = span
        if not (1 <= a <= b <= len(have_all)):
            raise FormatError(f"{note}: --lines {a}:{b} outside 1:{len(have_all)}")
        have = have_all[a - 1:b]
        where = f"lines {a}-{b}"
    else:
        starts = [i for i, l in enumerate(have_all) if l == want[0]]
        if len(starts) != 1:
            raise FormatError(f"{note}: the report's first line occurs {len(starts)} times "
                              f"(need exactly 1; use --lines A:B)")
        i = starts[0]
        have = have_all[i:i + len(want)]
        rest = [l for l in have_all[i + len(want):] if l.strip()]
        if have == want and rest and not ends_copy(rest[0]):
            return False, [f"{note}: the copy at lines {i + 1}-{i + len(want)} is followed by "
                           f"text before the next `---` or `## Resolutions`: {rest[0][:100]!r}"]
        where = f"lines {i + 1}-{i + len(have)}"
    if have == want:
        return True, [f"{note} {where}: identical to the agent's final message "
                      f"({len(want)} lines)"]
    diff = difflib.unified_diff(want, have, "agent final message", f"{note} {where}", lineterm="")
    return False, list(diff)


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("transcript")
    p.add_argument("-o", "--out")
    p.add_argument("--compare")
    p.add_argument("--lines", help="A:B, 1-based inclusive line range of the copy in the note")
    a = p.parse_args(argv)
    try:
        msg, warnings = extract(a.transcript)
        for w in warnings:
            print("warning: " + w, file=sys.stderr)
        if a.out:
            Path(a.out).write_text(msg if msg.endswith("\n") else msg + "\n", encoding="utf-8")
            print(f"wrote {a.out} ({len(lines_of(msg))} lines)", file=sys.stderr)
        if a.compare:
            span = None
            if a.lines:
                try:
                    x, y = (int(s) for s in a.lines.split(":"))
                except ValueError:
                    raise FormatError(f"--lines {a.lines!r}: expected A:B")
                span = (x, y)
            same, out = compare(msg, a.compare, span)
            print("\n".join(out))
            return 0 if same else 1
        if not a.out:
            sys.stdout.write(msg if msg.endswith("\n") else msg + "\n")
        return 0
    except FormatError as err:
        print(f"format error: {err}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
