import Risch.GC.C6c.SemTorsK
import Risch.GC.C6c.SemTors

/-!
# ADR 0065 C6c-6, S10: the structure argument over `Kᵢ`

`torsion_of_elementary_CK_of`: P8's `torsion_of_elementary_PK` for class C, from S2's conclusion (`resDivCK_res`,
being proved separately, taken as the hypothesis `hS2`, verbatim S2's conclusion for every `τ`, `DPlace`, place and
index) and the algebraicity of the residues at every `DPlace` over a place of `C_K` (`halg`; class P's
`res_isAlgebraic_P`, which `lamK_spec` needs). Trager's span step at `λ = lamK` (coordinate `k` through a root `ρ`),
S2 at `τ = embAt ρ`, `res_unseen_C`, and the generic descent with class C's inputs over `K` (`readsK_fin`,
`readsK_inf`, `coordK`, `kconstK`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

section TorsionK

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **S10 from S2** (the structure argument over `Kᵢ = NF P`), for one coordinate divisor. -/
theorem torsion_of_elementary_CK_of [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] {m : ℕ} {s : Risch.GC.K.WSuppK (NF P) Unit}
    {mD : Mults} (k : ℕ) (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (hS2 : ∀ (τ : NF P →+* Ck) (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF P))) (e : ℕ),
      DOverK (NF P) R τ p Q e →
      ∃ a : NF P, τ a = avgOver (τ NF.gen) (p.res R.gVal) ∧
        (m : ℚ) * crdK P a k = (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF P)) s mD Q : ℚ))
    (halg : ∀ (τ : NF P →+* Ck) (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF P))) (e : ℕ),
      DOverK (NF P) R τ p Q e → IsAlgebraic ℚ (p.res R.gVal))
    (D : Risch.GC.K.Divisor (inp.C.baseChange (NF P)))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF P)) s mD) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF P)) (N • D) 0 a := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ck, aeval ρ P.poly = 0 := by
    have hirr : Irreducible P.poly := Fact.out
    have hdeg : (P.poly.map (algebraMap ℚ Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨ρ, by rw [aeval_def, ← Polynomial.eval_map]; exact hρ⟩
  set τ := embAt P ρ hρ with hτ
  have hτg : τ NF.gen = ρ := embAt_gen _ ρ hρ
  obtain ⟨m', u, hm', hu, hordu⟩ := M4.P8.trager_span_any L R R.gVal hel (lamK P ρ hρ k)
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ m)).order = (m : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hord' : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF P))) (e : ℕ),
      DOverG (embRK (NF P) R τ) q Q e → (q.φ (u ^ m)).order = (e : ℤ) * (m' • D) Q := by
    intro q Q e hqQ
    obtain ⟨a, ha, hma⟩ := hS2 τ q Q e hqQ
    have hal := halg τ q Q e hqQ
    rw [hτg] at ha
    have hlam := lamK_spec P ρ hρ k _ hal a ha
    have h2 := hordu q
    rw [hlam] at h2
    rw [hφpow, Finsupp.smul_apply, nsmul_eq_mul]
    have hma' : (m : ℚ) * crdK P a k = (e : ℚ) * (D Q : ℚ) := by
      rw [congrFun hD Q]; exact hma
    have h3 : (((m : ℤ) * (q.φ u).order : ℤ) : ℚ) = (((e : ℤ) * ((m' : ℤ) * D Q) : ℤ) : ℚ) := by
      push_cast
      rw [h2]
      linear_combination (m' : ℚ) * hma'
    exact_mod_cast h3
  have hunseen' : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange (NF P)), a ≠ 0 →
      (q.φ (embRK (NF P) R τ a)).order = 0) → (q.φ (u ^ m)).order = 0 := by
    intro q hq
    have hq0 : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0 := fun a ha => by
      rw [← embRK_bcMap (NF P) R τ a]
      exact hq _ ((_root_.map_ne_zero _).2 ha)
    have h2 := hordu q
    rw [res_unseen_C R q hq0, map_zero, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  obtain ⟨a, ha⟩ := principal_descent_gen (embRK (NF P) R τ) τ R.x (embRK_C (NF P) R τ) (embRK_xF_K (NF P) R τ)
    (readsK_fin (NF P) inferInstance R hC hA τ) (readsK_inf (NF P) inferInstance R hC hA τ)
    (coordK (NF P) R hC hA τ) (kconstK (NF P) hA) (m' • D) (u ^ m) (pow_ne_zero _ hu) hord' hunseen'
  exact ⟨m', hm', a, ha⟩

end TorsionK

end Risch.GC.C6c
