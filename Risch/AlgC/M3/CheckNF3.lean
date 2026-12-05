import Risch.AlgC.M2.RB.BoundNF
import Risch.AlgC.M3.OrdRedK3

/-!
# ADR 0060 stage S5a: `checkNF3` supplies `HintK` and `HintInfK` (§11r)

* `polyIntK_of_boundNF3`, `checkNF3_of_boundNF3` (M2-S23a over `polysNF3`): past `boundNF3` a service prime
  passes `checkNF3`, so only finitely many primes are excluded.
* `checkNF_of_checkNF3`: `checkNF3` implies milestone 2's `checkNF` (its list is a prefix), so milestone 2's
  `hint_sepRed_of_checkNF` applies.
* `hintInfK_of_checkNF3`: `checkNF3` gives `HintInfK` (each of `μ`, `cinv`, `ys[r']` is listed).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GC.K Risch.NumField Risch.AlgC.M2

/-- **M2-S23's integrality over `polysNF3`.** Past `boundNF3`, every listed polynomial is `R`-integral. -/
lemma polyIntK_of_boundNF3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (n : ℕ) (s : Risch.GC.K.WSuppK (NF P) W) (f : Poly (NF P))
    (R : Risch.GC.K.DegOnePrime (NF P)) [Fact R.p.Prime] (σ : NF P →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp : boundNF3 P n s f < R.p) : ∀ a ∈ polysNF3 n s f, polyIntK R a = true := by
  classical
  set crds : NF P → List ℚ := fun x => (List.range P.d).map fun k =>
    if h : k < P.d then x.coord ⟨k, h⟩ else 0 with hcrds
  set Q : List ℚ := (List.range P.d).map (fun k => P.lowerCoeffNat k) ++
    (polysNF3 n s f).flatMap fun a => (List.range (a.natDegree + 1)).flatMap fun k => crds (a.coeff k) with hQ
  have hpQ : ratBound Q < R.p := hp
  have hint_q : ∀ q ∈ Q, pInt R.p q = true := fun q hq =>
    pInt_of_lt R.p q (lt_of_le_of_lt (le_ratBound hq) hpQ)
  have hPl : ∀ k < P.d, pInt R.p (P.lowerCoeffNat k) = true := fun k hk =>
    hint_q _ (List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
  intro a ha
  unfold polyIntK
  simp only [List.all_eq_true, List.mem_range]
  intro i hi
  refine pIntK_of_coords R hR hPl _ fun j => hint_q _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩⟩
  rw [hcrds]
  exact List.mem_map.2 ⟨j, List.mem_range.2 j.2, by simp⟩

/-- **M2-S23a over `polysNF3` (existence only).** Past `boundNF3`, a service prime passes `checkNF3`. -/
theorem checkNF3_of_boundNF3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (n : ℕ) (s : Risch.GC.K.WSuppK (NF P) W) (f : Poly (NF P)) (p : ℕ)
    (hdeg : Risch.GC.K.isDegOnePrime P 1 p = true) (hp : boundNF3 P n s f < p) (hlen : lenInf3 n s f = true) :
    checkNF3 (Risch.GC.K.nfAt P p) n s f = true := by
  have hpr : Fact p.Prime := ⟨(Risch.GC.K.isDegOnePrime_spec P hdeg).1⟩
  have : Fact (Risch.GC.K.nfAt P p).p.Prime := hpr
  obtain ⟨σ, hσ⟩ := Risch.GC.K.nfAt_realizes P 1 p hdeg
  rw [checkNF3, hlen, Bool.and_true]
  exact List.all_eq_true.2 (polyIntK_of_boundNF3 P n s f (Risch.GC.K.nfAt P p) σ hσ hp)

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-- `checkNF3` implies milestone 2's `checkNF` (its list is `polysNF3`'s prefix). -/
lemma checkNF_of_checkNF3 (R : Risch.GC.K.DegOnePrime K) (n : ℕ) (s : Risch.GC.K.WSuppK K W) (f : Poly K)
    (h : checkNF3 R n s f = true) : checkNF R s f = true := by
  unfold checkNF3 polysNF3 at h
  rw [Bool.and_eq_true, List.all_append, Bool.and_eq_true] at h
  exact h.1.1

/-- **`checkNF3` supplies `HintInfK`** (on a curve `C` with `superF C = some f`). -/
theorem hintInfK_of_checkNF3 [CharZero K] (R : Risch.GC.K.DegOnePrime K) (C : Curve K)
    (s : Risch.GC.K.WSuppK K W) (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (h : checkNF3 R C.n s f = true) : HintInfK R C s := by
  intro w hw
  unfold checkNF3 polysNF3 at h
  rw [Bool.and_eq_true, List.all_append, Bool.and_eq_true] at h
  have hl := List.all_eq_true.1 h.1.2
  have hmem : ∀ a ∈ [w.μ, w.cinv, lget w.ys (infArith C.n f.natDegree).2.2.2], a ∈ polysInf3 C.n s f :=
    fun a ha => List.mem_flatMap.2 ⟨w, hw, ha⟩
  have hlen := List.all_eq_true.1 h.2 w hw
  rw [hf, Option.getD_some]
  exact ⟨hl _ (hmem _ (by simp)), hl _ (hmem _ (by simp)), hl _ (hmem _ (by simp)), of_decide_eq_true hlen⟩

end Risch.AlgC.M3
