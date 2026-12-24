#!/usr/bin/env python3
"""The Tool-text test set, by rule (the lead, 2026-12-23, after gate 1932e3ec failed on Test/Adr70UR.lean).

Selection: every `Test/*.lean` (and `Test/Kernel/*.lean`) that imports a `Tool` module (`import Tool` or
`import Tool.X`), or that runs the built binary (names `bin/certirisch`, directly or as a script's argument): a test
that pins printed text or a claim either imports the tool or runs it. (The second clause since gate 8d035e11, which
failed on Test/Adr70URNotice.lean: it imports nothing and checks the binary's time-limit text through
scripts/check_still_working.py.)
Trigger: the branch changes anything that can change an output or a claim: a file under `Tool/` or `web/`, or
`coverage.json`. (CLAUDE.md rule 12 names only coverage.json and the help/:about text; this widens it; the rule's
text is the lead's.)

Usage: tool_text_tests.py [--base REV] [--list-only]
Prints "applies: yes|no (reason)" and, when it applies (or with --list-only), the files, one per line, for
`scripts/run_tests.py --only`. Exit 0.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IMPORT = re.compile(r'^import Tool(\.|\s|$)', re.M)
BINARY = re.compile(r'bin/certirisch')


def selected():
    files = sorted(ROOT.glob('Test/*.lean')) + sorted(ROOT.glob('Test/Kernel/*.lean'))
    return [str(f.relative_to(ROOT)) for f in files
            if IMPORT.search(t := f.read_text(encoding='utf-8')) or BINARY.search(t)]


def trigger(base):
    mb = subprocess.run(['git', '-C', str(ROOT), 'merge-base', base, 'HEAD'], capture_output=True, text=True).stdout.strip()
    changed = subprocess.run(['git', '-C', str(ROOT), 'diff', '--name-only', mb, 'HEAD'], capture_output=True,
                             text=True).stdout.split()
    hits = [f for f in changed if f.startswith('Tool/') or f.startswith('web/') or f.endswith('coverage.json')]
    return hits


def main(argv):
    base = argv[argv.index('--base') + 1] if '--base' in argv else 'origin/main'
    hits = trigger(base)
    sel = selected()
    if hits:
        print(f'applies: yes ({len(hits)} changed file(s) that can change output, e.g. {hits[0]})')
    else:
        print('applies: no (no change under Tool/ or web/, no coverage.json)')
    if hits or '--list-only' in argv:
        print('\n'.join(sel))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
