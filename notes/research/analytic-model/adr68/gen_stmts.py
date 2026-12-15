"""Generate the statement copies of Test/Adr68Statements.lean: AC-1 from Risch/Analytic/Coverage.lean, AC-2 from
Coverage2.lean and Coverage2b.lean (`python3 gen_stmts.py <worktree> ac1|ac2`)."""
import re, sys
from pathlib import Path
W = Path(sys.argv[1])
PART = sys.argv[2] if len(sys.argv) > 2 else 'ac1'
if PART == 'ac2':
    src = (W / 'Risch/Analytic/Coverage2.lean').read_text() + (W / 'Risch/Analytic/Coverage2b.lean').read_text()
    NS = 'Risch.Analytic.AC2'
elif PART == 'ac3':
    src = ''.join((W / f'Risch/Analytic/{f}.lean').read_text() for f in ['Coverage3', 'Coverage3b', 'Coverage3c'])
    NS = 'Risch.Analytic.AC3'
else:
    src = (W / 'Risch/Analytic/Coverage.lean').read_text()
    NS = 'Risch.Analytic.AC1'
NAMES_AC2 = ['integrateRational_real_all', 'algAnti_interval', 'algLogs_exist', 'interval_M1', 'interval_M2',
             'interval_M3', 'interval_M4_S3', 'logFormGerm_deriv', 'g0_germ6', 'sub_germ6', 'g0f_germ6', 'g0k_germ6',
             'sq_germ6', 'g0x_germ6', 'gc_germ6', 'gc5a_germ6']
NAMES = ['not_elementaryOn_of_germ', 'elementaryOn_inv', 'elementaryOn_arctan', 'elementaryOn_sqrt',
         'notElementary_germ_of_generated', 'notElementary_real_of_generated',
         'routeExpr6_notElementary_germ', 'routeExpr6_notElementary_real', 'routeExpr5_notElementary_germ',
         'routeExpr4_notElementary_germ', 'routeExpr3_notElementary_germ', 'routeExpr2_notElementary_germ',
         'routeExpr_notElementary_germ', 'risch_integral_germ', 'integrateK_germ',
         'integrateRational_germ', 'integrateRational_real',
         'integrateExpr_notElementary_on', 'routeTrig3_notElementary_on', 'routeExpr6_notElementary_on',
         'risch_notElementary_on', 'algC_notElementary_on', 'gaussian_not_elementaryOn']
NAMES_AC3 = ['integrateE_notElementary_germ', 'runE_unitScales', 'runE_notElementary_germ_U',
             'runE_notElementary_germ_I', 'runE_notElementary_germ_N1', 'integrateE_integral_germ',
             'runE_integral_germ_U', 'runE_integral_germ_I', 'realForm_cross_K']
EXTRA = {'integrateRational_germ': '(z₀ : ℂ) ', 'logFormGerm_deriv': '{z₀ : ℂ} '}   # the section variables
if PART == 'ac3':
    EXTRA = {n: '{k : ℕ} ' for n in NAMES_AC3}
    EXTRA['realForm_cross_K'] = ('{K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n} '
                                 '{f : LvlK K₀ n} ')
def stmt(name):
    i = src.index(f'\ntheorem {name} ') + 1
    import re as _re
    m = _re.compile(r':=( by)?[ ]*\n').search(src, i)   # the declaration's `:=` ends its line
    j = m.start()
    while src[j-1] not in ' \n' or _re.search(r'(letI|let \w+|set \w+) $', src[max(0, j-30):j]):
        m = _re.compile(r':=( by)?[ ]*\n').search(src, j + 2); j = m.start()
    s = src[i:j].rstrip()
    # split binders / conclusion at the top-level ` :` before the conclusion
    body = s[len(f'theorem {name} '):]
    if body.lstrip().startswith(':'):
        return EXTRA.get(name, '').strip(), body.lstrip()[1:].strip()
    depth = 0; k = None
    for idx, ch in enumerate(body):
        if ch in '([{⦃⟨': depth += 1
        elif ch in ')]}⦄⟩': depth -= 1
        elif ch == ':' and depth == 0 and body[idx+1:idx+2] in (' ', '\n') and body[idx-1:idx] in (' ', '\n', ')', '}', ']'):
            k = idx; break
    if k is None:
        raise SystemExit(f'no top-level colon in {name}')
    binders = (EXTRA.get(name, '') + body[:k]).strip()
    concl = body[k+1:].strip()
    return binders, concl
if PART == 'ac2':
    NAMES = NAMES_AC2
elif PART == 'ac3':
    NAMES = NAMES_AC3
out = []
for n in NAMES:
    b, c = stmt(n)
    ty = f'∀ {b},\n    {c}' if b else c
    out.append(f'-- {n}\ntheorem {n} :\n    {ty} :=\n  @_root_.{NS}.{n}\n'
               f'example : type_of% @{n} = type_of% @_root_.{NS}.{n} := rfl\n'
               f'#same_binders {n} _root_.{NS}.{n}\n')
print('\n'.join(out))
