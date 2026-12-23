#!/usr/bin/env python3
"""UW-preview: the native-vs-wasm parity check (ADR 0070 §26.4, §28). Untrusted tooling for the web preview; not a
CI step (making it one is trust-base work, for sign-off with full UW).

  compare.py inputs OUT.json REPO                    the inputs: corpus/textbook.json (100) + docs/tutorial.md (8)
                                                     + web/parity/extra_inputs.json (C7a's front end, T2-gcd)
  compare.py native CERTIRISCH INPUTS.json OUT.json  the native answers: `--json`, the text and `--details`, each in
                                                     its own process with --time-limit 0 (no limit, as in the worker)
  compare.py session                                 the scripted session, as JSON (parity.mjs's REPL_SESSION)
  compare.py native-repl CERTIRISCH INPUTS.json OUT.json
                                                     the native REPL (stdin not a terminal, --time-limit 0): each input
                                                     as a one-line session, and the scripted SESSION below
  compare.py check NATIVE.json WASM.json [NATIVE_REPL.json]
                                                     every wasm answer must equal the native one: the whole schema-3
                                                     JSON, the text and the details; with NATIVE_REPL, also every REPL
                                                     reply and the scripted session; then the negative controls,
                                                     and the display-claims check (with its control fixture)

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
    # Preview.2's additions (the lead, 2026-12-20): C7a's inputs (explicit curves, RootOf, single radicals, a perturbed
    # Chebyshev radicand, a genus refusal) and T2-gcd's (sin(2x)·cos(3x), cos(x/2)·cos(x/3)); each finishes well inside
    # the page's 60 s limit (slower inputs are page checks, not parity)
    rows += [{'id': e['id'], 'input': e['input']} for e in json.load(open(f'{repo}/web/parity/extra_inputs.json'))]
    json.dump(rows, open(out, 'w'), indent=0)
    print(f'{len(rows)} inputs')


def native(binary, inp, out):
    res = []
    for r in json.load(open(inp)):
        # the web pages' front end: refusals carry example inputs, not shell commands (as web/Preview.lean)
        run = lambda *a: subprocess.run([binary, '--time-limit', '0', '--internal-front', 'web', *a, r['input']],
                                        capture_output=True, text=True, timeout=1800)
        j, t, d, t40 = run('--json'), run(), run('--details'), run('--width', '40')
        res.append({'id': r['id'], 'input': r['input'], 'json': json.loads(j.stdout), 'text': t.stdout,
                    'details': d.stdout, 'text40': t40.stdout, 'exit': j.returncode})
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
        if n.get('text40') != a.get('text40'):
            out.append((n['id'], 'text40', 'the text laid out at width 40 differs'))
    out += [(i, 'extra', '') for i in w]
    return out


CHEB = 'x/√(x⁴ + 10x² − 96x − 71)'


def layout_ok(rows):
    """The simple page at each viewport, opened by a Chebyshev link in both encodings: the input read exactly, the text
    shown equal to the core's own layout at the width the page measured (so the page passed its width), the box set to
    `white-space: pre` and `overflow-x: auto` (the browser never re-wraps; a line the core cannot break scrolls), and
    the share link written with %20, never '+'."""
    if not rows:
        return False, ['no layout records']
    msgs = []
    forms = {r['form'] for r in rows}
    if forms != {'plus', 'pct20'}:
        msgs.append(f'link forms tested: {sorted(forms)}')
    for r in rows:
        tag = f"{r['viewport']} {r['form']}"
        if r.get('input') != CHEB:
            msgs.append(f'{tag}: ?q= read as {r.get("input")!r}')
        if not (20 <= r.get('cols', 0) <= 100) or r.get('text') != r.get('textAtCols'):
            msgs.append(f"{tag}: the text shown is not the core's layout at the measured width {r.get('cols')}")
        if r.get('whiteSpace') != 'pre' or r.get('overflowX') != 'auto':
            msgs.append(f"{tag}: white-space {r.get('whiteSpace')!r}, overflow-x {r.get('overflowX')!r}")
        share = r.get('share', '')
        if '+' in share.split('?q=', 1)[-1].replace('%2B', '') or '%20' not in share:
            msgs.append(f'{tag}: share link {share!r}')
        if not r.get('done'):
            msgs.append(f'{tag}: no answer')
    return not msgs, msgs


# The display claims (the lead, 2026-12-21): no answer may say its proved form is under --details unless that form is
# there (antiderivative.checked_form, or a "proved form" detail line). Control: fixtures/claims-twin-before.json, the
# output that said so for 1/(x·∛(x³+1)) while its display was a separately found formula, must be flagged.
CLAIM_PHRASES = ['form shown by --details', '--details for the proved form']


def claims_ok(res):
    lines = (res.get('notes') or []) + ([res['holds']] if res.get('holds') else [])
    if not any(ph in l for l in lines for ph in CLAIM_PHRASES):
        return True
    a = res.get('antiderivative') or {}
    return bool(a.get('checked_form')) or any(d.get('label') == 'proved form' for d in res.get('details', []))


def claims_check(nat):
    import os
    bad = [n['input'] for n in nat if not claims_ok(n['json'])]
    fx = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fixtures', 'claims-twin-before.json')))
    ctl = not claims_ok(fx)
    print(f"display claims: {len(nat) - len(bad)} of {len(nat)} answers ok" + (f"; VIOLATIONS: {bad}" if bad else ""))
    print(f"negctl display claims (the old 1/(x·∛(x³+1)) output): {'flagged' if ctl else 'NOT FLAGGED'}")
    return not bad and ctl


def check(natf, wasmf, nreplf=None):
    nat, wasm = json.load(open(natf)), json.load(open(wasmf))
    neg_ok_layout = []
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
    # the named buttons (the lead, 2026-12-20): each is on the page, runs its input, and the page shows the native text
    # for that input (content: the page lays it out at its measured width, which the layout check covers)
    NAMED = {'Chebyshev': 'x/sqrt(x^4 + 10*x^2 - 96*x - 71)', 'Lemniscate': '1/sqrt(1 - x^4)',
             'Abelian': '1/(3*y^2 + 1) where y^3 + y = x^3 + 1', 'Bring radical': 'y where y^5 + y = x'}
    # all whitespace dropped: the page breaks formulas at its own width (also before ·), which the layout check covers
    flat = lambda t: ''.join((t or '').split())

    def named_ok(named):
        got = {b.get('label'): b for b in named or []}
        for label, inp in NAMED.items():
            b, n = got.get(label, {}), next((n for n in nat if n['input'] == inp), None)
            if not (b.get('found') and b.get('input') == inp and n is not None and flat(b.get('out')) == flat(n['text'])):
                return False
        return True
    nm_ok = named_ok(ui.get('named'))
    if not nm_ok:
        ui_ok = False
    print(f"page: the named buttons (Chebyshev, Lemniscate, Abelian, Bring radical): {'ok' if nm_ok else 'FAILED'} "
          f"({[(b.get('label'), b.get('found'), b.get('status')) for b in ui.get('named') or []]})")
    # its controls: a changed answer under a button, and a missing button
    for label, edit_ in [("a named button's answer changed", lambda c: c[-1].__setitem__('out', c[-1].get('out', '') + ' changed')),
                         ('a named button missing', lambda c: c[1].__setitem__('found', False))]:
        c = copy.deepcopy(ui.get('named') or [])
        try:
            edit_(c)
            flagged = not named_ok(c)
        except (IndexError, KeyError):
            flagged = False
        neg_ok_layout.append(flagged)
        print(f'negctl {label}: {"flagged" if flagged else "NOT FLAGGED"}')
    print(f'page: example button, Stop, worker restarted: {"ok" if ui_ok else "FAILED"} ({ui})')
    if wasm.get('errors'):
        print('page errors:', wasm['errors'])
        ui_ok = False
    rf = wasm.get('refusalUi') or {}

    def refusal_ok(rf):
        return (rf.get('buttons') == [] and "certirisch '" not in rf.get('text', '')
                and 'abs (the absolute value) is not supported' in rf.get('text', ''))
    rf_ok = refusal_ok(rf)
    print(f"page refusal: the message only, no shell commands, no buttons: {'ok' if rf_ok else 'FAILED'} ({rf})")
    # its controls: a button in the refusal, a shell command in it
    for label, edit_ in [('a button in the refusal', lambda r: r.__setitem__('buttons', ['x*exp(x)'])),
                         ('a shell command in the refusal', lambda r: r.__setitem__('text', r.get('text', '') + " certirisch 'x'"))]:
        c = copy.deepcopy(rf)
        edit_(c)
        flagged = not refusal_ok(c)
        neg_ok_layout.append(flagged)
        print(f'negctl refusal {label}: {"flagged" if flagged else "NOT FLAGGED"}')
    ui_ok = ui_ok and rf_ok
    # the 60 s limit (the lead, 2026-12-20): the class runs' stop text during C7a, the generic text otherwise, on both pages
    C7A_STOP = ("Stopped after 60 s while CertiRisch's algebraic-curve runs were working on this integral; some take longer. "
                "The command-line tool allows a longer time limit.")
    GENERIC = "Stopped after 60 s (the page's time limit)."

    def limit_ok(lu):
        p, r = lu.get('page', {}), lu.get('repl', {})
        return (p.get('c7a', {}).get('status') == C7A_STOP and p.get('c7a', {}).get('statusLater') == C7A_STOP
                and p.get('c7a', {}).get('out') == ''
                and p.get('other', {}).get('status') == GENERIC and p.get('other', {}).get('statusLater') == GENERIC
                and C7A_STOP in r.get('c7a', '') and 'algebraic-curve' not in r.get('other', '')
                and lu.get('inputs', {}).get('c7a', '?') in r.get('c7a', '')
                and lu.get('inputs', {}).get('other', '?') in r.get('other', ''))
    lu = wasm.get('limitUi') or {}
    lim_ok = limit_ok(lu)
    print(f"60 s limit: the class runs' text during C7a, the generic text otherwise (page and REPL): "
          f"{'ok' if lim_ok else 'FAILED'} ({lu})")
    for label, edit_ in [('the generic text during C7a', lambda u: u['page']['c7a'].__setitem__('status', GENERIC)),
                         ("the class runs' text outside C7a", lambda u: u['page']['other'].__setitem__('status', C7A_STOP)),
                         ("the stop's message replaced by 'Ready.' a moment later", lambda u: u['page']['c7a'].__setitem__('statusLater', 'Ready.')),
                         ("the REPL's class-runs text outside C7a", lambda u: u['repl'].__setitem__('other', u['repl']['other'] + C7A_STOP)),
                         ("no class-runs text in the REPL", lambda u: u['repl'].__setitem__('c7a', u['repl']['c7a'].replace(C7A_STOP, '')))]:
        c = copy.deepcopy(lu)
        try:
            edit_(c)
            flagged = not limit_ok(c)
        except (KeyError, TypeError, AttributeError):
            flagged = False
        neg_ok_layout.append(flagged)
        print(f'negctl limit {label}: {"flagged" if flagged else "NOT FLAGGED"}')
    ui_ok = ui_ok and lim_ok
    lay_ok, lay_msgs = layout_ok(wasm.get('layout'))
    print(f"page layout (measured width, no re-wrap, both ?q= forms, %20 share links): {'ok' if lay_ok else 'FAILED'}")
    for m in lay_msgs:
        print('  ', m)
    ui_ok = ui_ok and lay_ok
    # the layout check's own controls: a line wider than the measured width, a '+' share link, a misread ?q=
    for label, edit_ in [('text not laid out at the measured width', lambda r: r.__setitem__('text', r['text'] + ' ')),
                         ('the browser allowed to re-wrap', lambda r: r.__setitem__('whiteSpace', 'pre-wrap')),
                         ("a share link with '+' for spaces", lambda r: r.__setitem__('share', r['share'].replace('%20', '+'))),
                         ('a misread ?q= input', lambda r: r.__setitem__('input', r['input'].replace(' ', '+')))]:
        c = copy.deepcopy(wasm.get('layout') or [])
        if c:
            edit_(c[-1])
        flagged = bool(c) and not layout_ok(c)[0]
        neg_ok_layout.append(flagged)
        print(f'negctl layout {label}: {"flagged" if flagged else "NOT FLAGGED"}')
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
    a40 = next(a for a in c['answers'] if a['ok'] and a.get('text40'))
    a40['text40'] = a40['text40'].replace('=', '≠', 1)
    controls.append(('text at width 40 changed', a40['id'], c))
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
    neg_ok = all(neg_ok_layout)
    for label, i, c in controls:
        flagged = c is not None and any(d[0] == i for d in alld(c)) and len(alld(c)) > base
        neg_ok &= flagged
        print(f'negctl {label} on {i}: {"flagged" if flagged else "NOT FLAGGED"}')
    claims = claims_check(nat)
    print('parity check:', 'PASSED' if ok and ui_ok and neg_ok and claims else 'FAILED')
    return ok and ui_ok and neg_ok and claims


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
