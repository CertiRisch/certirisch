#!/usr/bin/env python3
"""UW-preview: the native-vs-wasm parity check (ADR 0070 §26.4, §28). Untrusted tooling for the web preview; not a
CI step (making it one is trust-base work, for sign-off with full UW).

  compare.py inputs OUT.json REPO                    the inputs: corpus/textbook.json (100) + docs/tutorial.md (8)
  compare.py native CERTIRISCH INPUTS.json OUT.json  the native answers: `--json`, the text and `--details`, each in
                                                     its own process with --time-limit 0 (no limit, as in the worker)
  compare.py session                                 the scripted session, as JSON (parity.mjs's REPL_SESSION)
  compare.py native-repl CERTIRISCH INPUTS.json OUT.json
                                                     the native REPL (stdin not a terminal, --time-limit 0): each input
                                                     as a one-line session, and the scripted SESSION below
  compare.py check NATIVE.json WASM.json [NATIVE_REPL.json]
                                                     every wasm answer must equal the native one: the whole schema-3
                                                     JSON, the text and the details; with NATIVE_REPL, also every REPL
                                                     reply and the scripted session; then the negative controls

Exit 0 only if every answer agrees and every negative control is flagged.
"""
import copy, json, re, subprocess, sys
from urllib.parse import parse_qs, urlparse

# The scripted REPL session (state across lines: toggles, history, !n, the last answer).
SESSION = ['x*exp(x)', ':details', 'exp(x^2)', ':history', '!1', '!!', ':details', 'sqrt(1-x^2)', ':json',
           '1/(x^2+1)', ':json', ':as ascii', ':as latex', ':version', ':help', ':about', ':license', ':nonsense',
           '!9', '1/(x^4+1)', ':history']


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


def native_repl(binary, inp, out):
    run = lambda lines: subprocess.run([binary, '--time-limit', '0'], input=''.join(l + '\n' for l in lines),
                                       capture_output=True, text=True, timeout=1800).stdout
    res = {'lines': [{'id': r['id'], 'input': r['input'], 'out': run([r['input']])} for r in json.load(open(inp))],
           'session': {'lines': SESSION, 'out': run(SESSION)}}
    json.dump(res, open(out, 'w'))
    print(f"{len(res['lines'])} native REPL replies and a session of {len(SESSION)} lines")


def repl_diffs(nrepl, wasm):
    """(id, kind, detail) for every REPL reply (and the session) that differs."""
    w = wasm.get('repl') or {}
    wl = {a['id']: a for a in w.get('lines', [])}
    out = []
    for n in nrepl['lines']:
        a = wl.pop(n['id'], None)
        if a is None:
            out.append((n['id'], 'repl missing', ''))
        elif not a['ok']:
            out.append((n['id'], 'repl no answer', a['error']))
        elif a['out'] != n['out']:
            out.append((n['id'], 'repl', 'the REPL reply differs'))
    out += [(i, 'repl extra', '') for i in wl]
    ws = w.get('session') or {}
    if ws.get('lines') != nrepl['session']['lines']:
        out.append(('session', 'repl session', 'a different script'))
    elif ws.get('out') != nrepl['session']['out']:
        out.append(('session', 'repl session', 'the session output differs'))
    return out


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


def check(natf, wasmf, nreplf=None):
    nat, wasm = json.load(open(natf)), json.load(open(wasmf))
    nrepl = json.load(open(nreplf)) if nreplf else None
    alld = (lambda w: diffs(nat, w) + repl_diffs(nrepl, w)) if nrepl else (lambda w: diffs(nat, w))
    ds = diffs(nat, wasm)
    print(f'parity: {len(nat) - len({d[0] for d in ds})} of {len(nat)} answers equal (whole JSON, text, details); '
          f'{len(ds)} differences')
    for d in ds:
        print('  ', *d)
    ok = not ds
    if nrepl:
        rd = repl_diffs(nrepl, wasm)
        print(f"repl: {len(nrepl['lines']) - len({d[0] for d in rd if d[0] != 'session'})} of {len(nrepl['lines'])} "
              f"replies equal; session of {len(nrepl['session']['lines'])} lines "
              f"{'equal' if not any(d[0] == 'session' for d in rd) else 'DIFFERS'}")
        for d in rd:
            print('  ', *d)
        ok = ok and not rd
        rui = wasm.get('replUi', {})
        rui_ok = bool(rui.get('banner')) and parse_qs(urlparse(rui.get('url', '')).query).get('q') == ['x*exp(x)'] and \
            rui.get('transcript', '').count('∫ x·exp(x) dx = (x − 1)·exp(x) + C') >= 1 and rui.get('stopped')
        print(f"repl page: banner, an answer, the URL, Esc: {'ok' if rui_ok else 'FAILED'} ({ {k: str(v)[:80] for k, v in rui.items()} })")
        ok = ok and rui_ok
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
    if nrepl:
        c = copy.deepcopy(wasm)
        a = next(a for a in c['repl']['lines'] if a['ok'] and a['out'])
        a['out'] = a['out'].replace('=', '≠', 1)
        controls.append(('REPL reply changed', a['id'], c))
        c = copy.deepcopy(wasm)
        c['repl']['session']['out'] = c['repl']['session']['out'].replace('2  ', '2. ', 1)
        controls.append(('REPL session output changed (:history)', 'session', c))
    base = len(alld(wasm))
    neg_ok = True
    for label, i, c in controls:
        flagged = c is not None and any(d[0] == i for d in alld(c)) and len(alld(c)) > base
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
    elif a[0] == 'session':
        print(json.dumps(SESSION))
    elif a[0] == 'native-repl':
        native_repl(a[1], a[2], a[3])
    elif a[0] == 'check':
        sys.exit(0 if check(a[1], a[2], a[3] if len(a) > 3 else None) else 1)
    else:
        sys.exit(__doc__)
