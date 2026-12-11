import Risch.AlgC.M4.P7.ResFinP

/-!
# ADR 0062 P7-S5 (D): the residue divisor's identity at finite places

`resDivP_fin`: at a `DPlace` `p` over a finite place `v` with index `k`, `m · res_p(g dx) = k · mD(v)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P4 Risch.AlgC.M4.P3

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {W : Type} [Inhabited W]

lemma evalAt_bivL_map {T : Type} [Field T] (τ : ℚ →+* T) (G : List PQ) (ξ η : T) :
    evalAt ((Risch.AlgC.M4.P2.bivL G).map (mapRingHom τ)) ξ η =
      ∑ i ∈ Finset.range G.length, (tp (G.getD i 0)).eval₂ τ ξ * η ^ i := by
  rw [Risch.AlgC.M4.P2.bivL, Polynomial.map_sum, evalAt, Polynomial.map_sum, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X, coe_evalRingHom,
    coe_mapRingHom, eval_map]

/-- `a(α_w, y₀_w)` at a root `θ` is `a(α_w(θ), y₀_w(θ))`. -/
lemma eval_aList (inp : AlgInput) {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (α y : PQ) (θ : Ck) :
    (tp (evalPtK (aListP inp) α y)).eval₂ (algebraMap ℚ Ck) θ =
      aEvalP inp ((tp α).eval₂ (algebraMap ℚ Ck) θ) ((tp y).eval₂ (algebraMap ℚ Ck) θ) := by
  rw [eval₂_evalPtK, evalAt_bivL_map, aEvalP, aEval]
  have hlen : (aListP inp).length = inp.C.n := by simp [aListP, aCoords]
  rw [hlen]
  rfl

/-- `q·m` is an integer when `q.den ∣ m`. -/
lemma num_mul_of_den_dvd (q : ℚ) (m : ℕ) (h : q.den ∣ m) : (((q * m).num : ℤ) : ℚ) = q * m := by
  obtain ⟨c, rfl⟩ := h
  have : q * ((q.den * c : ℕ) : ℚ) = ((q.num * c : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [this, Rat.num_intCast]

lemma resDivP_fin_entry (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) (i : ℕ)
    (hi : i < (supportP F S inp N).fins.length) (j : ℕ) (hj : j < ((supportP F S inp N).fins[i]).places.length) :
    (((resDivP F S inp N).2.2.fin.getD i []).getD j 0 : ℚ) =
      ((((supportP F S inp N).fins[i]).places[j]).e : ℚ) * resReadFinP inp (((supportP F S inp N).fins[i]).places[j]) *
        (resDivP F S inp N).1 := by
  have hmem : ((((supportP F S inp N).fins[i]).places[j]).e : ℚ) *
      resReadFinP inp (((supportP F S inp N).fins[i]).places[j]) ∈
      (((supportP F S inp N).fins.map fun fw => fw.places.map fun w => (w.e : ℚ) * resReadFinP inp w).flatten ++
        (supportP F S inp N).inf.places.map (resReadInfP inp)) := by
    refine List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩, ?_⟩)
    exact List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩
  have hdvd := den_dvd_denLcmL _ hmem
  have hm1 : (resDivP F S inp N).1 = denLcmL
      (((supportP F S inp N).fins.map fun fw => fw.places.map fun w => (w.e : ℚ) * resReadFinP inp w).flatten ++
        (supportP F S inp N).inf.places.map (resReadInfP inp)) := rfl
  rw [hm1, ← num_mul_of_den_dvd _ _ hdvd]
  simp [resDivP, List.getD_eq_getElem?_getD, hi, hj]

end Risch.AlgC.M4.P7
