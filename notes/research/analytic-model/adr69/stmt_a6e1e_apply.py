"""Add A6e-E′/A6e-RE's rows (ADR 0069 §19.3, §19.5) to Test/Adr69Statements.lean and scripts/test_adr69_statements.py
(rows only; logic unchanged). Run after stmt_a6e1_apply.py."""
import importlib.util
import sys
from pathlib import Path

W = Path(sys.argv[1])
spec = importlib.util.spec_from_file_location('a6e1', Path(__file__).with_name('stmt_a6e1_apply.py'))
# reuse the copy helper without re-applying: load its source and exec only the helpers
src = Path(__file__).with_name('stmt_a6e1_apply.py').read_text()
helpers = src[:src.index('PINS = ')]
ns = {'__name__': 'helpers'}
sys.argv = [sys.argv[0], str(W)]
exec(helpers, ns)
copy = ns['copy']

PINS = r"""-- A6e-E′/A6e-RE's conclusions (ADR 0069 §19.3, signed off §19.5)
open Risch.Analytic.A6e Risch.Interval in
example (inp : Risch.Hyp.HypInput) (e : Risch.Build.Expr) (J : Set ℝ) :
    EAlong inp e J = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
      hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ) := rfl
open Risch.Analytic.A6e Risch.Interval in
example (inp : Risch.Hyp.HypInput) (e : Risch.Build.Expr) (J : Set ℝ) (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms) :
    RAlong inp e J VT = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (VT Y).1 (VT Y).2 := rfl

"""
names = ['hyp_e_along', 'hypB_e_along', 'hypK_e_along', 'hyp_e_along_base', 'hypB_e_along_base', 'hypK_e_along_base',
         'hyp_e_formB', 'hypB_e_formB', 'hypK_e_formB', 'hyp_e_formB_base', 'hypB_e_formB_base', 'hypK_e_formB_base']
lean = PINS + '\n'.join(copy('HypAlong', n) for n in names) + '\n'
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem hyp_e_along' not in s
s = s.replace('\nend Adr69Check', '\n-- ADR 0069 stage A6e-1: A6e-E′ and A6e-RE (§19.3, §19.5)\n' + lean + 'end Adr69Check', 1)
f.write_text(s)

rows = r"""    ('EAlong pin with pointwise equality (the withdrawn over-claim, §19.5)', None,
     '      hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ) := rfl',
     '      hypSrcFn inp Y =ᶠ[𝓝 (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ) := rfl', 'a different body'),
    ('RAlong pin without the real-value clause', None,
     '    RAlong inp e J VT = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧\n',
     '    RAlong inp e J VT = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧\n', 'a different body'),
    ('A6e-RE (HypK) with σ implicit', 'hypK_e_formB', '(σ : QF o.d →+* ℂ) {J : Set ℝ}', '{σ : QF o.d →+* ℂ} {J : Set ℝ}',
     'a binder change'),
"""
g = W / 'scripts/test_adr69_statements.py'
p = g.read_text()
assert 'EAlong pin with pointwise' not in p
p = p.replace(']\nHONEST = [', rows + ']\nHONEST = [', 1)


def stmt(text, name):
    i = text.index(f'theorem {name} ')
    j = text.index(':=', i)
    return text[i:j + 2]


tf = 'Test/Kernel/Adr46Hyp.lean'
add = (f"PATHS += [({tf!r}, s) for s in " + repr([stmt((W / tf).read_text(), 'path_hyp_e_along'),
                                                 'theorem kernel_condsOK : condsOK = true :=']) + "]\n")
p = p.replace('FILES = sorted(', add + 'FILES = sorted(', 1)
p = p.replace('A7 kernel files (`path_hyp_along`, `path_hypB_along`, `path_hypK_along`).',
              'A7 kernel files (`path_hyp_along`, `path_hypB_along`, `path_hypK_along`). A6e-E′/A6e-RE (§19.3, signed off\n'
              '§19.5) add pins of `EAlong` and `RAlong`, copies of their twelve statements, 3 controls, and the path pins of\n'
              '`path_hyp_e_along` and `kernel_condsOK`.', 1)
g.write_text(p)
print('applied')
