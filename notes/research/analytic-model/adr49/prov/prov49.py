"""Provenance of ~/scratch/review-adr49/REPORT.md (CLAUDE.md rule 10): replay the reviewer
session's writes of it, compare with the file, and check the final message contains it."""
import json, sys, os, subprocess, re
T = sys.argv[1]
REP = os.path.expanduser("~/scratch/review-adr49/REPORT.md")
rep = open(REP).read()
d = os.path.expanduser("~/scratch/a6a/prov/replay")
ev, last_text = [], None
for line in open(T):
    try: e = json.loads(line)
    except Exception: continue
    if e.get("type") != "assistant": continue
    for b in e["message"].get("content", []):
        if b.get("type") == "text": last_text = (e["timestamp"], b["text"])
        if b.get("type") != "tool_use": continue
        js = json.dumps(b["input"], ensure_ascii=False)
        if b["name"] in ("Write", "Edit") and "review-adr49/REPORT.md" in b["input"].get("file_path", ""):
            ev.append((e["timestamp"], b["name"], b["input"]))
        elif b["name"] == "Bash" and "review-adr49" in js and "REPORT.md" in js:
            ev.append((e["timestamp"], b["name"], b["input"]))
for t, n, i in ev:
    print(t, n, (i.get("command", "")[:140].replace("\n", " ") if n == "Bash" else i.get("file_path")))
    if n == "Bash":   # replay the heredoc Python that rewrites REPORT.md (text replacements only)
        c = i["command"]
        if "<<'EOF'" in c and ("open(p,'w')" in c or "open('REPORT.md','w')" in c):
            code = c.split("<<'EOF'\n", 1)[1].split("\nEOF", 1)[0]
            rr = subprocess.run([sys.executable, "-I", "-c", code], cwd=d, capture_output=True); print("  replayed edit exit", rr.returncode)
    if n == "Write": open(d + "/REPORT.md", "w").write(i["content"])
    elif n == "Edit":
        s = open(d + "/REPORT.md").read(); assert s.count(i["old_string"]) == 1
        open(d + "/REPORT.md", "w").write(s.replace(i["old_string"], i["new_string"]))
print("writes:", len(ev))
print("replayed == file:", os.path.exists(d + "/REPORT.md") and open(d + "/REPORT.md").read() == rep)
norm = lambda s: re.sub(r"\s+", " ", s).strip()
if last_text: print("final message", last_text[0], len(last_text[1]), "chars; contains the file:", norm(rep) in norm(last_text[1]))
