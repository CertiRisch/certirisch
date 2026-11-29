"""The theorem half of Test/Adr55Statements.lean, from the signed-off draft
(notes/decisions/0055-draft/signed/Draft.lean).

The draft's namespaces, sections, variables and opens are kept (in `namespace Adr55Check.T`), its
definitions dropped (they are pinned from the repository by gen_defs.py). Each stage-1 theorem is
copied verbatim and proved by the repository's theorem of the same name, with `type_of%` `rfl` and
`#same_binders`; TB-S11 (`ledgerFree_values`) is the restated text (the lead, 2026-11-26), taken from
the repository. Stage 2a's proved statements are copied and proved the same way: TB-S7, TB-S12b and
TB-S12c in the draft's text, TB-S12a and TB-S12 in their restated text (the lead, 2026-11-27, option
2), taken from the repository, and the new pin `buildFQ_ne_internal` (TB-S6's `internal` clause, stage
2a) and the new pin `buildFQ_undefined` (TB-S6's `undefined` clause, stage 2b-ii-a), taken from the
repository and placed after TB-S6. TB-S6 itself (stage 2b-ii-a′) and TB-S8a are copied in the draft's
text and proved the same way, and TB-S8 (stage 2b-ii-b) too. TB-S9's definition `towerBuilderFQ`
is copied in the draft's text and pinned to the repository's by `rfl`. A statement still to be proved becomes a stated proposition `<name>_P : Prop`, `∀ binders, conclusion`, its text the
draft's."""
import re, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from gen_defs import chunks, DECL

STAGE2 = {}  # no stated propositions left (TB-S8 proved in stage 2b-ii-b, 2026-11-29)
RESTATED = {'ledgerFree_values': ('Risch/TB/Ledger.lean',
                                  'TB-S11 as restated (the lead, 2026-11-26: Lg (b²) for every log entry)'),
            'loopStep_fresh': ('Risch/TB/Fuel.lean',
                               'TB-S12a (stage 2a) as restated (the lead, 2026-11-27, option 2: without sfIn)'),
            'fuelOf_sufficient': ('Risch/TB/Fuel.lean',
                                  'TB-S12 (stage 2a) as restated (the lead, 2026-11-27, option 2: every sfIn input)')}
LABEL = {'absorbed_nonvacuous': 'TB-S7 (stage 2a)', 'charged_le': 'TB-S12b (stage 2a)',
         'reached_charged_kinds': 'TB-S12c (stage 2a)',
         'buildFQ_refused_meaning': 'TB-S6 (stage 2b-ii-a′)',
         'sfIn_towerSF': 'TB-S8a (stage 2b)', 'buildFQ_complete': 'TB-S8 (stage 2b-ii-b)'}
# new statements (not in the draft), from the repository, each emitted after the draft's theorem named
NEW = {'buildFQ_refused_meaning': [('buildFQ_ne_internal', 'Risch/TB/L17.lean',
        "TB-S6's internal clause (stage 2a, L1 + L7 and L6; new pin, for the trust-base sign-off)"),
        ('buildFQ_undefined', 'Risch/TB/S6Undef.lean',
        "TB-S6's undefined clause (stage 2b-i/2b-ii-a; new pin, for the trust-base sign-off)")]}
# definitions pinned in the draft's text (copied verbatim, then `rfl` against the repository's)
DEFPIN = {'towerBuilderFQ': 'TB-S9 (completing ADR 0055)'}
TAG = 'ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)'

def stmt_of(chunk):
    """The declaration's text up to its proof: the first `:=` at bracket depth 0."""
    depth = 0
    for i, ch in enumerate(chunk):
        if ch in '([{⦃':
            depth += 1
        elif ch in ')]}⦄':
            depth -= 1
        elif ch == ':' and depth == 0 and chunk[i + 1:i + 2] == '=':
            return chunk[:i].rstrip()
        elif ch == '\n' and depth == 0 and chunk[i + 1:].lstrip(' ').startswith('| '):
            return chunk[:i].rstrip()
    raise SystemExit('no `:=` in ' + chunk.split('\n')[0])

def split_binders(stmt, name):
    """`theorem name BINDERS : CONCL` → (BINDERS, CONCL), splitting at the first depth-0 colon."""
    head = re.match(r'theorem \S+', stmt)
    rest = stmt[head.end():]
    depth = 0
    for i, ch in enumerate(rest):
        if ch in '([{⦃':
            depth += 1
        elif ch in ')]}⦄':
            depth -= 1
        elif ch == ':' and depth == 0 and rest[i + 1:i + 2] != '=':
            return rest[:i].strip(), rest[i + 1:].strip()
    raise SystemExit('no conclusion in ' + name)

def repo_stmt(root, path, name):
    src = open(f'{root}/{path}').read()
    for c in chunks(src):
        m = DECL.match(c.split('\n')[0])
        if m and m.group(2) == name:
            return stmt_of(c)
    raise SystemExit(f'{name} not in {path}')

def gen(root):
    src = open(f'{root}/notes/decisions/0055-draft/signed/Draft.lean').read()
    out, pending, nss = [], [], []
    in_mutual = False
    thm_names, prop_names = [], []

    def emit(name, st, tag, opens):
        prefix = '.'.join(nss)
        orig = '_root_.Risch.TB.' + (prefix + '.' if prefix else '') + name
        copy = 'Adr55Check.T.' + (prefix + '.' if prefix else '') + name
        out.extend(opens)
        out.append(f'-- {name}: {tag}')
        out.append(st + ' := by')
        out.append(f'  first | (apply {orig} <;> assumption) | exact {orig} | (apply @{orig} <;> assumption)')
        out.append(f'#same_type {copy} {orig}')
        out.append(f'#same_binders {copy} {orig}')
        out.append('')
        thm_names.append(name)
    for c in chunks(src):
        first = c.split('\n')[0]
        if in_mutual:
            if first == 'end':
                in_mutual = False
            continue
        if first.startswith('import ') or first.startswith('/-!') or first.startswith('/-') and not first.startswith('/--'):
            continue
        if first.startswith('/--') or re.match(r'^open .* in$', first):
            pending.append(c); continue
        if first.startswith('mutual'):
            in_mutual = True; pending = []; continue
        if first.startswith('namespace '):
            n = first.split()[1]
            if n == 'Risch.TB':
                out.append('namespace Adr55Check.T\nopen Risch.TB')
            else:
                nss.append(n); out.append(f'namespace {n}\nopen Risch.TB.{".".join(nss)}')
            continue
        if first.startswith('end'):
            parts = first.split()
            if len(parts) > 1 and parts[1] == 'Risch.TB':
                out.append('end Adr55Check.T')
            else:
                if len(parts) > 1 and nss and parts[1] == nss[-1]:
                    nss.pop()
                out.append(first)
            continue
        m = DECL.match(first)
        if m:
            kind, name = m.group(1), m.group(2)
            if kind == 'def' and name in DEFPIN:
                prefix = '.'.join(nss)
                orig = '_root_.Risch.TB.' + (prefix + '.' if prefix else '') + name
                copy = 'Adr55Check.T.' + (prefix + '.' if prefix else '') + name
                out.extend(p for p in pending if p.startswith('open '))
                pending = []
                out.append(f'-- {name}: {DEFPIN[name]}: text of {TAG}')
                out.append(c.rstrip())
                out.append(f'example : @{copy} = @{orig} := rfl')
                out.append('')
                thm_names.append(name)
                continue
            if kind not in ('theorem', 'lemma'):
                pending = []; continue
            # the docstring is dropped (not compared); `open … in` lines are kept
            opens = [p for p in pending if p.startswith('open ')]
            pending = []
            if name in STAGE2:
                st = stmt_of(c)
                b, concl = split_binders(st, name)
                out.extend(opens)
                out.append(f'-- {name} ({STAGE2[name]}, stage 2b): stated proposition, text of {TAG}')
                out.append(f'def {name}_P : Prop :=\n  ∀ {b},\n    {concl}' if b else f'def {name}_P : Prop :=\n  {concl}')
                out.append('')
                prop_names.append(name)
                for nn, npath, ntag in NEW.get(name, []):
                    emit(nn, repo_stmt(root, npath, nn), ntag, [])
                continue
            if name in RESTATED:
                path, tag = RESTATED[name]
                st = repo_stmt(root, path, name)
            else:
                st, tag = stmt_of(c), 'text of ' + TAG
                if name in LABEL:
                    tag = LABEL[name] + ': ' + tag
            emit(name, st, tag, opens)
            for nn, npath, ntag in NEW.get(name, []):
                emit(nn, repo_stmt(root, npath, nn), ntag, [])
            continue
        out.extend(pending); pending = []
        out.append(c)
    return '\n'.join(out), thm_names, prop_names

if __name__ == '__main__':
    text, t, p = gen(sys.argv[1])
    print(text)
    sys.stderr.write(f'theorems {len(t)}: {" ".join(t)}\nstage-2 propositions {len(p)}: {" ".join(p)}\n')
