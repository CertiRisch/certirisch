#!/usr/bin/env python3
"""Give the site's code content-hashed names and fill in its versions (the lead's design v0, 2026-12-20).

Usage: python3 -I web/finish_site.py SITE_DIR

Run by web/build_web.sh on the assembled site (after build.json), once. GitHub Pages lets browsers cache every file
for 10 minutes (`cache-control: max-age=600`, also for hashed names), so a page must name its own release's files and
nothing else. In / and in repl/:

- Lasm's stub app.js (a fixed name for app.<h>.js) is dropped: the worker imports app.<h>.js itself, and app.<h>.js
  names its own app.<h>.wasm.
- worker.js gets its app's names and the build, and the name worker.<hash>.js.
- the page's script (page.js, repl/repl.js) gets the build, its worker's name and the reload line, and a hashed name;
  so does its stylesheet (style.css, repl/repl.css). index.html, the only unhashed entry, names both.
- worker-stub.js becomes worker.js: the permanent stub that answers old pages (which load worker.js) with the reload
  line in their own protocol.
- build.json gets the names (`files`), which web/parity reads.

The handshake (the page's BUILD against every worker message's `build`) is the backstop. Checks: no placeholder is
left, and every file a page names exists.
"""
import hashlib
import json
import os
import re
import sys

RELOAD = 'CertiRisch has been updated. Please reload the page.'   # the lead's wording, 2026-12-20
TOKEN = re.compile(r'__CERTIRISCH_[A-Z]+__')
DIRS = [('', 'page.js', 'style.css'), ('repl/', 'repl.js', 'repl.css')]


def die(msg):
    sys.exit(f'finish_site: {msg}')


def read(p):
    with open(p, encoding='utf-8') as f:
        return f.read()


def write(p, s):
    with open(p, 'w', encoding='utf-8') as f:
        f.write(s)


def fill(s, values):
    for k, v in values.items():
        s = s.replace(f'__CERTIRISCH_{k}__', v)
    return s


def hashed(site, rel, content):
    """Write `content` under `rel`'s stem plus its hash; remove `rel`; return the new name (relative to its dir)."""
    d, base = os.path.split(rel)
    stem, ext = os.path.splitext(base)
    name = f'{stem}.{hashlib.sha256(content.encode()).hexdigest()[:12]}{ext}'
    write(os.path.join(site, d, name), content)
    os.remove(os.path.join(site, rel))
    return name


def main():
    if len(sys.argv) != 2:
        die('usage: finish_site.py SITE_DIR')
    site = sys.argv[1]
    build_path = os.path.join(site, 'build.json')
    build = json.loads(read(build_path))
    if 'files' in build:
        die('the site is already finished (build.json has files)')
    b12 = build['commit'][:12]
    files = {}
    for d, page, css in DIRS:
        p = lambda n: os.path.join(site, d, n)
        stub = read(p('app.js'))
        apps = sorted(set(re.findall(r'app\.[0-9a-f]{8,}\.js', stub)))
        if len(apps) != 1:
            die(f'{d}app.js names {apps}, not one app.<hash>.js')
        app = apps[0]
        wasms = sorted(set(re.findall(r'app\.[0-9a-f]{8,}\.wasm', read(p(app)))))
        if len(wasms) != 1:
            die(f'{d}{app} names {wasms}, not one app.<hash>.wasm')
        wasm = wasms[0]
        os.remove(p('app.js'))
        worker = hashed(site, d + 'worker.js', fill(read(p('worker.js')), {'APP': app, 'WASM': wasm, 'BUILD': b12}))
        write(p('worker.js'), fill(read(p('worker-stub.js')), {'RELOAD': RELOAD}))
        os.remove(p('worker-stub.js'))
        page_name = hashed(site, d + page, fill(read(p(page)), {'BUILD': b12, 'WORKER': worker, 'RELOAD': RELOAD}))
        css_name = hashed(site, d + css, read(p(css)))
        html = read(p('index.html'))
        for old, new in [(f'src="{page}"', f'src="{page_name}"'), (f'href="{css}"', f'href="{css_name}"')]:
            if html.count(old) != 1:
                die(f'{d}index.html: {old} found {html.count(old)} times, not once')
            html = html.replace(old, new)
        write(p('index.html'), fill(html, {'RELOAD': RELOAD}))
        files[d or '/'] = {'page': page_name, 'css': css_name, 'worker': worker, 'app': app, 'wasm': wasm}
    # checks: no placeholder left; every name a page's chain uses exists
    for root, _, names in os.walk(site):
        for n in names:
            if n.endswith(('.js', '.html', '.css', '.json')):
                left = TOKEN.findall(read(os.path.join(root, n)))
                if left:
                    die(f'{os.path.relpath(os.path.join(root, n), site)} still has {sorted(set(left))}')
    for d, names in files.items():
        for n in names.values():
            if not os.path.isfile(os.path.join(site, '' if d == '/' else d, n)):
                die(f'{d}{n} is missing')
    build['files'] = files
    write(build_path, json.dumps(build) + '\n')
    print(f'finish_site: {json.dumps(files)}')


if __name__ == '__main__':
    main()
