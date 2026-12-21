#!/usr/bin/env python3
"""The publish's carry-over: keep what the published release's pages load, for one release (the lead's design v0,
2026-12-20).

Usage: python3 -I web/carry_over.py OLD_DIR TARGET_DIR

OLD_DIR is the site as published now; TARGET_DIR is the new site about to be published (web/publish_web.sh's clone,
already holding the new files). Browsers may cache any file for 10 minutes (GitHub Pages' max-age=600), so a visitor
may still run the old release's index.html for a while after the push. Every file the old index.html and
repl/index.html reach (following src/href in the pages and the quoted file names in its scripts and stylesheets) is
copied from OLD_DIR into TARGET_DIR:

- if TARGET_DIR has no file of that name (hashed names: the old release's own page, worker, app and wasm; Preview.2's
  fixed names page.js, app.js, style.css that the new release no longer uses);
- or if it is a script (.js) that differs: the old pages' worker at a fixed name (Preview.2's worker.js, where the new
  release puts its permanent stub) must stay the old pages' own worker for this one release.

Never copied: index.html (each page's entry is the new one), and anything else TARGET_DIR has (build.json, images,
notices: the new ones). Files older than the published release are not reached, so they are dropped. Prints one line
per copied file.
"""
import os
import re
import shutil
import sys

HTML_REF = re.compile(r'(?:src|href)="([^"#?]+)')
CODE_REF = re.compile(r'''['"](?:\./)?([A-Za-z0-9_][A-Za-z0-9_./-]*\.(?:js|mjs|wasm|css|json|png|txt))['"]''')


def reached(old):
    todo = [p for p in ['index.html', 'repl/index.html'] if os.path.isfile(os.path.join(old, p))]
    seen = set(todo)
    while todo:
        rel = todo.pop()
        with open(os.path.join(old, rel), 'rb') as f:
            text = f.read().decode('utf-8', 'replace')
        refs = HTML_REF.findall(text) if rel.endswith('.html') else CODE_REF.findall(text)
        for r in refs:
            if ':' in r or r.startswith('/'):
                continue
            q = os.path.normpath(os.path.join(os.path.dirname(rel), r))
            if q.startswith('..') or q in seen or not os.path.isfile(os.path.join(old, q)):
                continue
            seen.add(q)
            if q.endswith(('.js', '.mjs', '.css', '.html')):
                todo.append(q)
    return sorted(seen)


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: carry_over.py OLD_DIR TARGET_DIR')
    old, target = sys.argv[1], sys.argv[2]
    for rel in reached(old):
        if os.path.basename(rel) == 'index.html':
            continue
        src, dst = os.path.join(old, rel), os.path.join(target, rel)
        if os.path.exists(dst):
            if not rel.endswith(('.js', '.mjs')):
                continue
            with open(src, 'rb') as a, open(dst, 'rb') as b:
                if a.read() == b.read():
                    continue
            how = 'the old version kept'
        else:
            how = 'kept'
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(src, dst)
        print(f'{rel}\t{how}')


if __name__ == '__main__':
    main()
