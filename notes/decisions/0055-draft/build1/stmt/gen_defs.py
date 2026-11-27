"""Generate the definition pins of Test/Adr55Statements.lean from Risch/TB/{Check,Builder,Interface}.lean.

Each signed-off source file is copied into `namespace Adr55Check.<File>` with every definition,
structure and inductive renamed `<name>_C` (bodies then refer to the repository's originals, so each
copy pins one body), followed by its pin: `@copy = @orig` (`rfl`, or the original's equation lemma
for a recursive definition), `#same_inductive copy orig` for a structure or inductive. Theorems are
dropped here (the statements are copied from the signed-off draft separately)."""
import re, sys

START = re.compile(r'^(/--|/-!|/-|--|def |noncomputable |abbrev |theorem |lemma |structure |inductive |'
                   r'instance |namespace |end |end$|section|variable |open |universe |mutual|@\[|'
                   r'set_option |attribute |omit |include |#|private |protected )')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected )?(noncomputable def|def|abbrev|theorem|lemma|'
                  r'structure|inductive|instance) (\S+)')

def chunks(src):
    lines = src.split('\n')
    out, cur = [], []
    in_comment = False
    for ln in lines:
        if in_comment:
            cur.append(ln)
            if '-/' in ln:
                in_comment = False
            continue
        if START.match(ln):
            if cur:
                out.append(cur)
            cur = [ln]
            if (ln.startswith('/-') ) and '-/' not in ln:
                in_comment = True
        else:
            cur.append(ln)
    if cur:
        out.append(cur)
    return ['\n'.join(c) for c in out]

def gen(path, fname, rec_hint=()):
    src = open(path).read()
    cs = chunks(src)
    out = []
    pending = []   # docstrings / `open … in` lines waiting for their declaration
    nss = []       # namespace stack inside Risch.TB
    pins = []
    in_mutual = False
    for c in cs:
        first = c.split('\n')[0]
        if first.startswith('import '):
            continue
        if first.startswith('/--') or re.match(r'^open .* in$', first):
            pending.append(c); continue
        if first.startswith('namespace '):
            n = first.split()[1]
            if n == 'Risch.TB':
                out.append(f'namespace Adr55Check.{fname}\nopen Risch.TB')
            else:
                nss.append(n)
                out.append(c + f'\nopen Risch.TB.{".".join(nss)}')
            continue
        if first.startswith('end'):
            parts = first.split()
            if len(parts) > 1 and parts[1] == 'Risch.TB':
                out.extend(pins); pins = []
                out.append(f'end Adr55Check.{fname}')
            elif len(parts) > 1 and nss and parts[1] == nss[-1]:
                out.extend(pins); pins = []
                nss.pop(); out.append(c)
            elif in_mutual and len(parts) == 1:
                in_mutual = False; out.append(c); out.extend(pins); pins = []
            else:
                out.append(c)
            continue
        if first.startswith('mutual'):
            in_mutual = True; out.append(c); continue
        m = DECL.match(first)
        if m:
            kind, name = m.group(1), m.group(2)
            if kind in ('theorem', 'lemma'):
                pending = []; continue
            if kind == 'instance':
                raise SystemExit(f'instance in {path}: {first}')
            cname = name + '_C'
            c2 = c.replace(f'{kind} {name}', f'{kind} {cname}', 1)
            if kind in ('structure', 'inductive'):
                short = name.split('.')[-1]
                head, _, rest = c2.partition('\n')
                rest = re.sub(r'(?<![\w.])' + re.escape(short) + r'(?![\w\'])', short + '_C', rest)
                c2 = head + '\n' + rest
            out.extend(pending); pending = []
            out.append(c2)
            if name.startswith('_root_.'):
                orig = name[len('_root_.'):]; copy = cname[len('_root_.'):]
            else:
                prefix = '.'.join(nss)
                orig = 'Risch.TB.' + (prefix + '.' if prefix else '') + name
                copy = f'Adr55Check.{fname}.' + (prefix + '.' if prefix else '') + cname
            if kind in ('structure', 'inductive'):
                p = f'#same_inductive {copy} {orig}'
                if kind == 'structure':
                    for ln in c.split('\n')[1:]:
                        fm = re.match(r'^\s+(\w+)\s*:', ln)
                        if not fm:
                            continue
                        depth = 0
                        for i, ch in enumerate(ln):
                            if ch in '([{': depth += 1
                            elif ch in ')]}': depth -= 1
                            elif ch == ':' and ln[i + 1:i + 2] == '=' and depth == 0:
                                p += f'\nexample : @{orig}.{fm.group(1)}._default = @{copy}.{fm.group(1)}._default := rfl'
                                break
            else:
                recs = re.findall(r'let rec (\w+)', c)
                if recs:
                    # one such definition: `bpass`, whose `go` recurses on a list (its copy's `go` calls
                    # the copy's): by induction
                    if recs != ['go'] or name != 'bpass':
                        raise SystemExit(f'unexpected let rec in {name}: {recs}')
                    p = (f"example : @{copy} = @{orig} := by\n"
                         f"  have h0 : @{copy}.go = @{orig}.go := by\n"
                         f"    repeat' (apply funext; intro)\n"
                         f"    rename_i ps b\n"
                         f"    induction ps generalizing b with\n"
                         f"    | nil => rfl\n"
                         f"    | cons p ps ih =>\n"
                         f"      rw [{copy}.go, {orig}.go]\n"
                         f"      split <;> simp_all\n"
                         f"  repeat' (apply funext; intro)\n"
                         f"  unfold {copy} {orig}; rw [h0]")
                else:
                    p = f'example : @{copy} = @{orig} := by pin_def {copy} {orig}'
            if in_mutual:
                pins.append(p)
            else:
                out.append(p)
            continue
        # sections, variables, opens, universes, comments
        out.extend(pending); pending = []
        out.append(c)
    return '\n'.join(out)

if __name__ == '__main__':
    root = sys.argv[1]
    for f in ['Check', 'Builder', 'Interface']:
        print(f'/-! ## Definitions of `Risch/TB/{f}.lean` -/\n')
        print(gen(f'{root}/Risch/TB/{f}.lean', f))
        print()
