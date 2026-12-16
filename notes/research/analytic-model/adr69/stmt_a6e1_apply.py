"""Add A6e-1's rows to Test/Adr69Statements.lean and scripts/test_adr69_statements.py (rows only; logic unchanged)."""
import sys
from pathlib import Path

W = Path(sys.argv[1])
SRC = {'LogForm': (W / 'Risch/Analytic/LogForm.lean').read_text(),
       'HypAlong': (W / 'Risch/Analytic/HypAlong.lean').read_text()}
OPENS = ('Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 '
         'Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute')
SIB = ('{L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] ')


def sig_of(text, name):
    i = text.index(f'theorem {name} ')
    body = text[i + len(f'theorem {name} '):]
    depth = 0
    colon = None
    for idx, ch in enumerate(body):
        if ch in '([{⦃':
            depth += 1
        elif ch in ')]}⦄':
            depth -= 1
        elif depth == 0 and colon is not None and body.startswith(':=', idx) and (
                body[idx + 2] == '\n' or body.startswith(' by', idx + 2)):
            end = idx
            break
        elif ch == ':' and depth == 0 and colon is None and body[idx + 1] in ' \n':
            colon = idx
    return body[:colon].rstrip(), body[colon + 1:end].strip('\n').rstrip()


def copy(file, name, extra=''):
    binders, concl = sig_of(SRC[file], name)
    concl = '\n'.join(('  ' + l if l.strip() else l) for l in concl.split('\n'))
    return (f'-- {name}\nopen {OPENS} in\ntheorem {name} :\n    ∀ {extra}{binders},\n{concl} :=\n'
            f'  @_root_.Risch.Analytic.A6e.{name}\n'
            f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6e.{name} := rfl\n'
            f'#same_binders {name} _root_.Risch.Analytic.A6e.{name}\n')


PINS = r"""-- D-L, D-F, D-H: bodies (A6e-1, signed off 2026-12-15, §18.11)
open Risch.Analytic.A6e in
example (V : ℂ → ℂ) (T : LTerms) (J : Set ℝ) :
    exclLF V T J = {t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t ∨ cu.2 t = 0} := rfl
open Risch.Analytic.A6e in
example (T : LTerms) (J Z : Set ℝ) (ℓ : ℕ → ℝ → ℂ) :
    ContLogLF T J Z ℓ = ∀ i < T.length, ContinuousOn (ℓ i) (J \ Z) ∧
      ∀ t ∈ J \ Z, Complex.exp (ℓ i t) = (T.getD i (0, 0)).2 t := rfl
open Risch.Analytic.A6e in
example (V : ℂ → ℂ) (T : LTerms) (ℓ : ℕ → ℝ → ℂ) (t : ℝ) :
    antiLF V T ℓ t = V t + ∑ i ∈ Finset.range T.length, (T.getD i (0, 0)).1 * ℓ i t := rfl
open Risch.Analytic.A6e in
example (T : LTerms) : jumpLF T = AddSubgroup.closure {w | ∃ cu ∈ T, w = 2 * Real.pi * Complex.I * cu.1} := rfl
open Risch.Analytic.A6e in
example (a : Lvl 0) : lvlFn a = AC1.ratFnC (show Frac ℚ from a).1 := rfl
open Risch.Analytic.A6e in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0) (z : ℂ) :
    lvlKFn σ a z = (CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).eval₂ σ z /
      (CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).eval₂ σ z := rfl
open Risch.Analytic.A6e in
example (rs : RootSumX 0) (α z : ℂ) :
    rootFn rs α z = ∑ k ∈ Finset.range ((CompPoly.CPolynomial.toPoly rs.S).natDegree + 1),
      lvlFn ((CompPoly.CPolynomial.toPoly rs.S).coeff k) z * α ^ k := rfl
open Risch.Analytic.A6e in
example {g : Lvl 0} (c : TowerIntegralCert Tower.base g) :
    baseTerms c = c.logs.map (fun cu => (((cu.1 : ℚ) : ℂ), lvlFn cu.2)) ++
      c.roots.flatMap fun rs => (rootsC rs).toList.map fun α => (α, rootFn rs α) := rfl
open Risch.Analytic.A6e in
example (P : Lvl 0) (J : Set ℝ) (Y : ℂ → ℂ) :
    HypAlong P J Y = ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = lvlFn P z := rfl
open Risch.Analytic.A6e in
example (inp : Risch.Hyp.HypInput) (Y : ℂ → ℂ) (z : ℂ) :
    hypSrcFn inp Y z = inp.src.eval z (Y z) (fun _ => 0) := rfl
open Risch.Analytic.A6e Risch.Hyp.EvenPart in
example {inp : Risch.Hyp.HypInput} (f : HypFull inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypV f Y z = lvlFn f.base.v z + lvlFn f.odd z * Y z ∧ hypTerms f = baseTerms f.base := ⟨rfl, rfl⟩
open Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {inp : Risch.Hyp.HypInput} (f : HypBFull inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypBV f Y z = lvlFn f.base.v z + lvlFn f.w z * Y z ∧
    hypBTerms f Y = baseTerms f.base ++ (nzB f.logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * Y z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : Risch.Hyp.HypInput}
    (f : HypKFull k inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypKV σ f Y z = lvlFn f.base.v z + lvlKFn σ f.w z * Y z ∧
    hypKTerms σ f Y = baseTerms f.base ++ (nzK f.logs).flatMap fun l =>
      [(σ l.c, fun z => lvlKFn σ l.a z + lvlKFn σ l.b z * Y z),
       (-σ l.c, fun z => lvlKFn σ l.a z - lvlKFn σ l.b z * Y z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6e in
example (J : Set ℝ) (g V : ℂ → ℂ) (T : LTerms) :
    FormB J g V T = let Z := exclLF V T J
      ((∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
        ∀ ℓ, ContLogLF T J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T) := rfl

"""

names = [('LogForm', 'logForm_along', ''), ('LogForm', 'contLogLF_exists', ''),
         ('HypAlong', 'hyp_along', ''), ('HypAlong', 'hypB_along', ''), ('HypAlong', 'hypK_along', ''),
         ('HypAlong', 'hyp_along6', ''), ('HypAlong', 'hypB_along6', ''), ('HypAlong', 'hypK_along6', ''),
         ('HypAlong', 'hyp_along6_base', ''), ('HypAlong', 'hypB_along6_base', ''),
         ('HypAlong', 'hypK_along6_base', ''),
         ('HypAlong', 'hyp_bridge_evX', SIB), ('HypAlong', 'hyp_bridge_norm_evX', SIB),
         ('HypAlong', 'hypK_bridge_evX', SIB), ('HypAlong', 'hypK_bridge_norm_evX', SIB),
         ('HypAlong', 'hyp_hnz', ''), ('HypAlong', 'hypB_hnz', ''), ('HypAlong', 'hypK_hnz', ''),
         ('HypAlong', 'hyp_along\'', ''), ('HypAlong', 'hypB_along\'', ''), ('HypAlong', 'hypK_along\'', '')]
lean = PINS + '\n'.join(copy(f, n, x) for f, n, x in names) + '\n'
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem logForm_along' not in s
s = s.replace('import Risch.Analytic.RiobooCheck\n', 'import Risch.Analytic.RiobooCheck\nimport Risch.Analytic.HypAlong\n', 1)
s = s.replace('\nend Adr69Check', '\n-- ADR 0069 stage A6e-1 (§18)\n' + lean + 'end Adr69Check', 1)
f.write_text(s)

rows = r"""    ('A6e-C without the order clause (false: exclLF_zero_term, T = [(1, 0)], g = V = 0: hid holds, Z = J is not discrete)',
     'logForm_along', '(hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t ∧ meromorphicOrderAt cu.2 t ≠ ⊤)',
     '(hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t)', 'a false statement'),
    ('A6e-C with the lattice ⊥ (false: g = 0, T = [(1, id), (−1, id)] on ℝ; ℓ₁ = ℓ₂ + 2πi left of 0, ℓ₁ = ℓ₂ right of it: the change is 2πi)',
     'logForm_along', '(F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T :=\n', '(F t₁ - antiLF V T ℓ t₁) ∈ (⊥ : AddSubgroup ℂ) :=\n',
     'a false statement'),
    ('A6e-C at excluded points too (false: ℓ is free on Z, so F − antiLF takes any value at t ∈ Z)', 'logForm_along',
     '∀ t₁ ∈ J \\ Z, ∀ t₂ ∈ J \\ Z,\n            (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T :=\n',
     '∀ t₁ ∈ J, ∀ t₂ ∈ J,\n            (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T :=\n', 'a false statement'),
    ('exclLF pin without the zero clause', None,
     '{t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t ∨ cu.2 t = 0} := rfl',
     '{t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t} := rfl', 'a different body'),
    ('jumpLF pin without 2πi', None, 'AddSubgroup.closure {w | ∃ cu ∈ T, w = 2 * Real.pi * Complex.I * cu.1} := rfl',
     'AddSubgroup.closure {w | ∃ cu ∈ T, w = cu.1} := rfl', 'a different body'),
    ('HypAlong pin with Y² = −P', None, 'AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = lvlFn P z := rfl',
     'AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = -lvlFn P z := rfl', 'a different body'),
    ('hypBTerms pin with both pair coefficients +c', None,
     '       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)] := ⟨rfl, rfl⟩',
     '       (((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)] := ⟨rfl, rfl⟩', 'a different body'),
    ('FormB pin without the discreteness clause', None,
     '      ((∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧\n      ∃ F : ℝ → ℂ,', '      (∃ F : ℝ → ℂ,', 'a different body'),
    ('A6e-K with σ implicit', 'hypK_along', '(σ : QF d →+* ℂ) {J : Set ℝ}', '{σ : QF d →+* ℂ} {J : Set ℝ}',
     'a binder change'),
"""
g = W / 'scripts/test_adr69_statements.py'
p = g.read_text()
assert 'A6e-C without the order clause' not in p
p = p.replace(']\nHONEST = [', rows + ']\nHONEST = [', 1)


def stmt(text, name):
    i = text.index(f'theorem {name} ')
    j = text.index(':=', i)
    return text[i:j + 2]


t6 = (W / 'Test/Adr69A6e1.lean').read_text()
p6 = [stmt(t6, n) for n in ['jumpLF_nil', 'exclLF_id', 'exclLF_pole', 'exclLF_zero_term', 'hypAlong_zero_false',
                             'arctan_formB', 'inv_formB', 'log_cancel_formB']]
add = "T6 = 'Test/Adr69A6e1.lean'\nPATHS += [(T6, s) for s in " + repr(p6) + "]\n"
for fam, nm in [('Hyp', 'path_hyp_along'), ('HypB', 'path_hypB_along'), ('HypK', 'path_hypK_along')]:
    tf = f'Test/Kernel/Adr46{fam}.lean'
    add += f"PATHS += [({tf!r}, s) for s in " + repr([stmt((W / tf).read_text(), nm)]) + "]\n"
p = p.replace('FILES = sorted(', add + 'FILES = sorted(', 1)
p = p.replace('**The path-test statement check.**',
              'Stage A6e-1 (§18) adds pins of D-L, D-F, D-H and `FormB`, copies of its fifteen built statements and of the\n'
              '`hnz` discharges and their corollaries, 9 controls, and path pins on `Test/Adr69A6e1.lean` and the three\n'
              'A7 kernel files (`path_hyp_along`, `path_hypB_along`, `path_hypK_along`).\n\n**The path-test statement check.**', 1)
g.write_text(p)
print('applied')
