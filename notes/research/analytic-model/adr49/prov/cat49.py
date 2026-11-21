"""Did the reviewer session print ~/scratch/review-adr49/REPORT.md in full? Compare the output of its
`cat` of the file with the file; print the session's final message length."""
import json, os, sys
T = sys.argv[1]
rep = open(os.path.expanduser('~/scratch/review-adr49/REPORT.md')).read()
ids, last = set(), None
for l in open(T):
    try: e = json.loads(l)
    except Exception: continue
    m = e.get('message', {})
    if e.get('type') == 'assistant':
        for b in m.get('content', []):
            if b.get('type') == 'tool_use' and b['name'] == 'Bash' and b['input'].get('command', '').strip() == 'cat ~/scratch/review-adr49/REPORT.md':
                ids.add(b['id'])
            if b.get('type') == 'text': last = (e['timestamp'], b['text'])
    if e.get('type') == 'user' and isinstance(m.get('content'), list):
        for b in m['content']:
            if b.get('type') == 'tool_result' and b.get('tool_use_id') in ids:
                c = b['content']; c = c if isinstance(c, str) else ''.join(x.get('text', '') for x in c)
                print('cat output == file:', c.rstrip('\n') == rep.rstrip('\n'), len(c), 'chars')
print('final message', last[0], len(last[1]), 'chars')
