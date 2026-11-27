"""The theorem half of Test/Adr55Statements.lean, from the signed-off draft
(notes/decisions/0055-draft/signed/Draft.lean).

The draft's namespaces, sections, variables and opens are kept (in `namespace Adr55Check.T`), its
definitions dropped (they are pinned from the repository by gen_defs.py). Each stage-1 theorem is
copied verbatim and proved by the repository's theorem of the same name, with `type_of%` `rfl` and
`#same_binders`; TB-S11 (`ledgerFree_values`) is the restated text (the lead, 2026-11-26), taken from
the repository. Each stage-2 theorem becomes a stated proposition `<name>_P : Prop`, `∀ binders,
conclusion`, its text the draft's."""
import re, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from gen_defs import chunks, DECL

STAGE2 = {  # name: label
    'buildFQ_refused_meaning': 'TB-S6', 'absorbed_nonvacuous': 'TB-S7', 'buildFQ_complete': 'TB-S8',
    'sfIn_towerSF': 'TB-S8a', 'loopStep_fresh': 'TB-S12a', 'charged_le': 'TB-S12b',
    'reached_charged_kinds': 'TB-S12c', 'fuelOf_sufficient': 'TB-S12'}
RESTATED = {'ledgerFree_values': ('Risch/TB/Ledger.lean',
                                  'TB-S11 as restated (the lead, 2026-11-26: Lg (b²) for every log entry)')}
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
            if kind not in ('theorem', 'lemma'):
                pending = []; continue
            prefix = '.'.join(nss)
            orig = '_root_.Risch.TB.' + (prefix + '.' if prefix else '') + name
            copy = 'Adr55Check.T.' + (prefix + '.' if prefix else '') + name
            # the docstring is dropped (not compared); `open … in` lines are kept
            opens = [p for p in pending if p.startswith('open ')]
            pending = []
            if name in STAGE2:
                st = stmt_of(c)
                b, concl = split_binders(st, name)
                out.extend(opens)
                out.append(f'-- {name} ({STAGE2[name]}, stage 2): stated proposition, text of {TAG}')
                out.append(f'def {name}_P : Prop :=\n  ∀ {b},\n    {concl}' if b else f'def {name}_P : Prop :=\n  {concl}')
                out.append('')
                prop_names.append(name)
                continue
            if name in RESTATED:
                path, tag = RESTATED[name]
                st = repo_stmt(root, path, name)
            else:
                st, tag = stmt_of(c), 'text of ' + TAG
            out.extend(opens)
            out.append(f'-- {name}: {tag}')
            out.append(st + ' := by')
            out.append(f'  first | (apply {orig} <;> assumption) | exact {orig} | (apply @{orig} <;> assumption)')
            out.append(f'#same_type {copy} {orig}')
            out.append(f'#same_binders {copy} {orig}')
            out.append('')
            thm_names.append(name)
            continue
        out.extend(pending); pending = []
        out.append(c)
    return '\n'.join(out), thm_names, prop_names

if __name__ == '__main__':
    text, t, p = gen(sys.argv[1])
    print(text)
    sys.stderr.write(f'theorems {len(t)}: {" ".join(t)}\nstage-2 propositions {len(p)}: {" ".join(p)}\n')
