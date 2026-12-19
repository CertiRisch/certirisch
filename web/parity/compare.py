#!/usr/bin/env python3
"""UW-preview: the native-vs-wasm parity check (ADR 0070 §26.4, §28). Untrusted tooling for the web preview; not a
CI step (making it one is trust-base work, for sign-off with full UW).

  compare.py inputs OUT.json REPO                    the inputs: corpus/textbook.json (100) + docs/tutorial.md (8)
  compare.py native CERTIRISCH INPUTS.json OUT.json  the native answers: `--json`, the text and `--details`, each in
                                                     its own process with --time-limit 0 (no limit, as in the worker)
  compare.py check NATIVE.json WASM.json             every wasm answer must equal the native one: the whole schema-3
                                                     JSON, the text and the details; then the negative controls

Exit 0 only if every answer agrees and every negative control is flagged.
"""
import copy, json, re, subprocess, sys


def inputs(out, repo):
    rows = [{'id': e['id'], 'input': e['input']} for e in json.load(open(f'{repo}/corpus/textbook.json'))]
    tut = open(f'{repo}/docs/tutorial.md').read()
    for k, b in enumerate(re.findall(r'<!-- example.*?-->(.*?)<!-- /example -->', tut, re.S), 1):
        m = re.search(r'```input\n(.*?)\n```', b, re.S)
        if m:
            rows.append({'id': f'tut-{k:02d}', 'input': m.group(1)})
    json.dump(rows, open(out, 'w'), indent=0)
    print(f'{len(rows)} inputs')


def native(binary, inp, out):
    res = []
    for r in json.load(open(inp)):
        run = lambda *a: subprocess.run([binary, '--time-limit', '0', *a, r['input']], capture_output=True, text=True,
                                        timeout=1800)
        j, t, d = run('--json'), run(), run('--details')
        res.append({'id': r['id'], 'input': r['input'], 'json': json.loads(j.stdout), 'text': t.stdout,
                    'details': d.stdout, 'exit': j.returncode})
    json.dump(res, open(out, 'w'))
    print(f'{len(res)} native answers')


def diffs(nat, wasm):
    """(id, kind, detail) for every answer that differs."""
    out, w = [], {a['id']: a for a in wasm['answers']}
    for n in nat:
        a = w.pop(n['id'], None)
        if a is None:
            out.append((n['id'], 'missing', ''))
            continue
        if not a['ok']:
            out.append((n['id'], 'no answer', a['error']))
            continue
        r, m = n['json'], a['msg']['result']
        key = lambda j: (j.get('verdict'), (j.get('antiderivative') or {}).get('text'))
        if key(r) != key(m):
            out.append((n['id'], 'verdict/text', f'{key(r)} vs {key(m)}'))
        elif r != m:
            out.append((n['id'], 'json', 'fields ' + ', '.join(sorted(k for k in set(r) | set(m) if r.get(k) != m.get(k)))))
        if n['text'] != a['msg']['text']:
            out.append((n['id'], 'text', 'the rendered text differs'))
        if n['details'] != a['msg']['details']:
            out.append((n['id'], 'details', 'the rendered details differ'))
    out += [(i, 'extra', '') for i in w]
    return out


def check(natf, wasmf):
    nat, wasm = json.load(open(natf)), json.load(open(wasmf))
    ds = diffs(nat, wasm)
    print(f'parity: {len(nat) - len({d[0] for d in ds})} of {len(nat)} answers equal (whole JSON, text, details); '
          f'{len(ds)} differences')
    for d in ds:
        print('  ', *d)
    ok = not ds
    ui = wasm.get('ui', {})
    ui_ok = (ui.get('readyAgain') and ui.get('afterStop') == 'Stopped.' and ui.get('during', '').startswith('Running')
             and ui.get('example', {}).get('out', '').strip() != '')
    ex = ui.get('example', {})
    nat_ex = next((n for n in nat if n['input'] == ex.get('input')), None)
    if nat_ex and ex.get('out') != nat_ex['text']:
        ui_ok = False
    print(f'page: example button, Stop, worker restarted: {"ok" if ui_ok else "FAILED"} ({ui})')
    if wasm.get('errors'):
        print('page errors:', wasm['errors'])
        ui_ok = False
    # negative controls: each perturbation of the wasm answers must be flagged on its entry
    controls = []
    def ctl(label, pick, edit):
        c = copy.deepcopy(wasm)
        for a in c['answers']:
            if a['ok'] and pick(a['msg']):
                edit(a['msg'])
                controls.append((label, a['id'], c))
                return
        controls.append((label, None, None))
    ctl('antiderivative text + " + 1"', lambda m: (m['result'].get('antiderivative') or {}).get('text'),
        lambda m: m['result']['antiderivative'].__setitem__('text', m['result']['antiderivative']['text'] + ' + 1'))
    ctl('verdict notElementary -> integral', lambda m: m['result'].get('verdict') == 'notElementary',
        lambda m: m['result'].__setitem__('verdict', 'integral'))
    ctl('first note dropped', lambda m: m['result'].get('notes'),
        lambda m: m['result'].__setitem__('notes', m['result']['notes'][1:]))
    ctl('rendered text changed', lambda m: m['text'], lambda m: m.__setitem__('text', m['text'].replace('=', '≠', 1)))
    c = copy.deepcopy(wasm)
    dropped = c['answers'].pop(len(c['answers']) // 2)
    controls.append(('answer removed', dropped['id'], c))
    base = len(ds)
    neg_ok = True
    for label, i, c in controls:
        flagged = c is not None and any(d[0] == i for d in diffs(nat, c)) and len(diffs(nat, c)) > base
        neg_ok &= flagged
        print(f'negctl {label} on {i}: {"flagged" if flagged else "NOT FLAGGED"}')
    print('parity check:', 'PASSED' if ok and ui_ok and neg_ok else 'FAILED')
    return ok and ui_ok and neg_ok


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'inputs':
        inputs(a[1], a[2])
    elif a[0] == 'native':
        native(a[1], a[2], a[3])
    elif a[0] == 'check':
        sys.exit(0 if check(a[1], a[2]) else 1)
    else:
        sys.exit(__doc__)
