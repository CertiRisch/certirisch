import Risch.AlgC.M2.RB.PsiOf
import Risch.AlgC.M1.ResZeroIff

/-!
# ADR 0058 part B, B4 (trigger T7, 2026-12-01): M2-S17 `logBlocks_res` is false at a zero `mᵢ`

M2-S17 (Appendix A; as amended in §11i) takes the multiplier lists `ms`, `Ns` with no hypothesis on their
entries. If `mᵢ = 0` for every factor, `hu` reads `g·ord u = 0`: it holds with every `u` the default `AElt`,
whose value is `0` (so `u′/u = 0`), and then every block's value is `0`, whatever `logBlocks`' body does, as
long as it reads its `u`s from `us`. The conclusion would make the integrand's residue `0` at every place,
which entry 1.1.3.4:423 (in `S₂`, a nonzero residue: `resZero` is false) refutes. The texts are stated here
with `logBlocks` as a parameter `lb`, because its body is S5's (unwritten at this point); `ReadsUs lb` is the
only property used. The same holds of v3's text (`g = 1`).
-/

open Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 CompPoly

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Adr58BB4S17Counter

abbrev F2 : FactorDeliverable := Risch.AlgC.F2.factorSystemNF

/-- The type of `logBlocks` as amended in §11i. -/
abbrev LB : Type :=
  AlgInput → List (List PQ) → List ℕ → List ℕ → List (List ℕ) → List (List AElt) → List (PQ × List (PQ × AElt))

/-- M2-S17 as amended in §11i, with `logBlocks` a parameter. -/
def SignedS17 (lb : LB) : Prop :=
  ∀ (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (cs : List (List PQ))
    (hcs : checkPsi F (resFactors inp) cs = true)
    (hnl : ∃ R ∈ resFactors inp, 2 ≤ R.natDegree) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt))
    (hu : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (i : ℕ), i < (resFactors inp).length →
      2 ≤ ((resFactors inp).getD i 0).natDegree →
      ∀ k < ((resFactors inp).getD i 0).natDegree, ∀ ρ ∈ rootsZ Ck ((resFactors inp).getD i 0),
      ∀ p : DPlace Ck L, ((gs.getD i []).getD k 1 : ℚ) *
        ((p.φ (R.eval ρ ((us.getD i []).getD k default))).order : ℚ) =
        (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) *
          coordAt ((resFactors inp).getD i 0).natDegree ρ (avgOver ρ (p.res (R.gVal - g0Val R))) k)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
    p.res (R.gVal - g0Val R - ((lb inp cs ms Ns gs us).map (blockVal R)).sum) = 0

/-- `lb` takes its blocks' `u`s from `us`. -/
def ReadsUs (lb : LB) : Prop :=
  ∀ inp cs ms Ns gs us, ∀ b ∈ lb inp cs ms Ns gs us, ∀ cu ∈ b.2, ∃ i k, cu.2 = (us.getD i []).getD k default

def inp423 : AlgInput := ⟨⟨2, [pX ^ 3 - 1, 0]⟩, [0, pX], (1 - pX ^ 3) * (4 - pX ^ 3)⟩

lemma superM1_423 : superM1 inp423.C = true := by native_decide
lemma den_423 : inp423.den ≠ 0 := by native_decide
lemma resZero_423 : resZero inp423 = false := by native_decide
lemma len_423 : (resFactors inp423).length = 2 := by native_decide
lemma nl_423 : ((resFactors inp423).getD 0 0).natDegree = 6 := by native_decide

/-- `psiOf`'s answer on 423 (`ψ₁(z) = z/3`, the linear factor `z` mapped to `0`). -/
def cs423 : List (List PQ) := [[0, pC (1 / 3) * pX, 0, 0, 0, 0], [0]]

lemma checkPsi_423 : checkPsi F2 (resFactors inp423) cs423 = true := by native_decide

/-- The default `AElt` evaluates to `0`. -/
lemma eval_default {inp : AlgInput} {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] (R : AlgReal inp Ck L) (ρ : Ck) : R.eval ρ default = 0 := by
  simp [AlgReal.eval, show (default : AElt).num = [] from rfl]

/-- **M2-S17 (as amended; and as in v3) is false at `mᵢ = 0`.** -/
theorem not_signedS17 (lb : LB) (hlb : ReadsUs lb) : ¬ SignedS17 lb := by
  intro h
  have hnot : ¬ ResidueFree inp423 := by
    rw [← resZero_iff inp423 superM1_423 den_423, resZero_423]; exact Bool.false_ne_true
  simp only [ResidueFree, not_forall] at hnot
  obtain ⟨Ck, L, _, _, _, _, _, _, _, R, p, hp⟩ := hnot
  have hg0 : g0Val R = 0 := by
    simp only [g0Val, show inp423.num.getD 0 0 = 0 from rfl]
    rw [show R.vx 0 = 0 from by simp [AlgReal.vx]]; exact zero_div _
  have hnl : ∃ R ∈ resFactors inp423, 2 ≤ R.natDegree :=
    ⟨(resFactors inp423).getD 0 0, by
      rw [List.getD_eq_getElem _ _ (by rw [len_423]; omega)]; exact List.getElem_mem _, by rw [nl_423]; omega⟩
  have hc := h F2 inp423 ⟨superM1_423, den_423⟩ (by decide) cs423 checkPsi_423 hnl
    (List.replicate 2 0) [] [] [] (fun Ck' L' _ _ _ _ _ _ _ R' i hi _ k _ ρ _ p' => by
      have hm : ((List.replicate 2 0 : List ℕ).getD i 1 : ℚ) = 0 := by
        rw [len_423] at hi
        interval_cases i <;> rfl
      rw [hm, zero_mul, zero_mul]
      simp [eval_default]) R p
  have hb : ((lb inp423 cs423 (List.replicate 2 0) [] [] []).map (blockVal R)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    refine Finset.sum_eq_zero fun ρ _ => List.sum_eq_zero fun y hy => ?_
    obtain ⟨cu, hcu, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, k, hik⟩ := hlb _ _ _ _ _ _ b hb cu hcu
    rw [hik]
    simp [eval_default]
  rw [hb, sub_zero, hg0, sub_zero] at hc
  exact hp hc

end Adr58BB4S17Counter
