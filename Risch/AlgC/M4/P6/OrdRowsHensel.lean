import Risch.AlgC.M4.P6.OrdRowsSpec
import Risch.AlgC.M4.P6.Branch

/-!
# ADR 0062 P6-D8: the rows' Hensel lists are the branch's truncations

`hensel_trunc`: for a root `Z*` of `G ∈ E⟦t⟧[Z]` whose derivative is a unit at `t = 0`, any sequence obeying Hensel's
linear step `zᵢ = −κ·[tⁱ] G(z<ᵢ)` is `Z*`'s coefficients. `hList_spec`: `hList` is such a sequence after `oEv θ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.AlgC.M1

section Trunc

variable {E : Type*} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

lemma coeff_mul_of_low (A δ : PowerSeries E) (i : ℕ) (hδ : ∀ j < i, PowerSeries.coeff j δ = 0) :
    PowerSeries.coeff i (A * δ) = cc A * PowerSeries.coeff i δ := by
  obtain ⟨δ', rfl⟩ := (PowerSeries.X_pow_dvd_iff).2 hδ
  rw [mul_left_comm, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeff_sq_of_low (δ k : PowerSeries E) (i : ℕ) (hi : 1 ≤ i) (hδ : ∀ j < i, PowerSeries.coeff j δ = 0) :
    PowerSeries.coeff i (k * δ ^ 2) = 0 := by
  obtain ⟨δ', rfl⟩ := (PowerSeries.X_pow_dvd_iff).2 hδ
  rw [show k * (PowerSeries.X ^ i * δ') ^ 2 = PowerSeries.X ^ (2 * i) * (k * δ' ^ 2) by ring,
    PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

/-- **Hensel's linear step, truncated.** -/
theorem hensel_trunc (G : (PowerSeries E)[X]) (Zs : PowerSeries E) (hZ : G.IsRoot Zs) (κ : E)
    (hκ : κ * (G.map cc).derivative.eval (cc Zs) = 1) (z : ℕ → E) (c : ℕ) (h0 : 0 < c → z 0 = cc Zs)
    (hz : ∀ i, 1 ≤ i → i < c →
      z i = -(κ * PowerSeries.coeff i (G.eval (PowerSeries.mk fun j => if j < i then z j else 0)))) :
    ∀ i < c, z i = PowerSeries.coeff i Zs := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [h0 hi, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set T : PowerSeries E := PowerSeries.mk fun j => if j < i then z j else 0 with hTdef
  have hT : ∀ j < i, PowerSeries.coeff j T = PowerSeries.coeff j Zs := fun j hj => by
    rw [hTdef, PowerSeries.coeff_mk, if_pos hj, ih j hj (by omega)]
  set δ := Zs - T with hδdef
  have hδ : ∀ j < i, PowerSeries.coeff j δ = 0 := fun j hj => by rw [hδdef, map_sub, hT j hj, sub_self]
  have hδi : PowerSeries.coeff i δ = PowerSeries.coeff i Zs := by
    rw [hδdef, map_sub, hTdef, PowerSeries.coeff_mk, if_neg (lt_irrefl i), sub_zero]
  obtain ⟨k, hk⟩ := G.binomExpansion T δ
  rw [show T + δ = Zs by rw [hδdef]; ring, hZ.eq_zero] at hk
  have h := congrArg (PowerSeries.coeff i) hk
  rw [map_zero, map_add, map_add, coeff_mul_of_low _ _ i hδ, coeff_sq_of_low δ k i hi1 hδ, add_zero,
    hδi] at h
  have hcc : cc (G.derivative.eval T) = (G.map cc).derivative.eval (cc Zs) := by
    rw [cc_eval, Polynomial.derivative_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hT 0 hi1]
  rw [hcc] at h
  rw [hz i hi1 hi]
  linear_combination κ * h + PowerSeries.coeff i Zs * hκ

end Trunc

section List

variable (p : ℕ) [Fact p.Prime]

lemma hList_succ (c : ℕ) (μ κ z₀ : PF p) (ev : ℕ → List (PF p) → List (PF p)) :
    hList p (c + 1) μ κ z₀ ev = hStep p μ κ z₀ ev (hList p c μ κ z₀ ev) c := by
  rw [hList, List.range_succ, List.foldl_append]; rfl

lemma hList_length (μ κ z₀ : PF p) (ev : ℕ → List (PF p) → List (PF p)) :
    ∀ c, (hList p c μ κ z₀ ev).length = c
  | 0 => rfl
  | c + 1 => by
    rw [hList_succ, hStep]
    split_ifs with h
    · subst h; rfl
    · rw [List.length_append, hList_length μ κ z₀ ev c]; rfl

lemma hList_getD (μ κ z₀ : PF p) (ev : ℕ → List (PF p) → List (PF p)) :
    ∀ c c', c ≤ c' → ∀ j < c, (hList p c' μ κ z₀ ev).getD j 0 = (hList p c μ κ z₀ ev).getD j 0 := by
  intro c c' hcc'
  induction c', hcc' using Nat.le_induction with
  | base => intro j _; rfl
  | succ c' hc ih =>
    intro j hj
    rw [hList_succ, hStep]
    split_ifs with h
    · omega
    · rw [List.getD_append _ _ _ _ (by rw [hList_length]; omega), ih j hj]

lemma hList_getD_last (μ κ z₀ : PF p) (ev : ℕ → List (PF p) → List (PF p)) (i : ℕ) :
    (hList p (i + 1) μ κ z₀ ev).getD i 0 =
      if i = 0 then z₀.modByMonic μ else (-(κ * (ev (i + 1) (hList p i μ κ z₀ ev)).getD i 0)).modByMonic μ := by
  rw [hList_succ, hStep]
  split_ifs with h
  · subst h; rfl
  · rw [List.getD_append_right _ _ _ _ (by rw [hList_length]), hList_length, Nat.sub_self]; rfl

end List

section Spec

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L] (θ : L) (μ : PF p)
  (hμ : (CPolynomial.toPoly μ).Monic) (hφ : oEv θ μ = 0)

local notation "cc" => (PowerSeries.constantCoeff (R := L))

include hμ hφ

/-- **`hList` is the branch.** If `ev` computes `G(Z)`'s coefficients and `Z*` is the root of `G` at `z₀`, the list
gives `Z*`'s first `c` coefficients. -/
theorem hList_spec (G : (PowerSeries L)[X]) (Zs : PowerSeries L) (hZ : G.IsRoot Zs) (κ z₀ : PF p)
    (hz₀ : oEv θ z₀ = cc Zs) (hκ : oEv θ κ * (G.map cc).derivative.eval (cc Zs) = 1)
    (ev : ℕ → List (PF p) → List (PF p))
    (hev : ∀ c' Z, ∀ i < c', oEv θ ((ev c' Z).getD i 0) = PowerSeries.coeff i (G.eval (oSer (oEv θ) Z)))
    (c : ℕ) : ∀ i < c, oEv θ ((hList p c μ κ z₀ ev).getD i 0) = PowerSeries.coeff i Zs := by
  have hstab : ∀ i < c, (hList p c μ κ z₀ ev).getD i 0 = (hList p (i + 1) μ κ z₀ ev).getD i 0 :=
    fun i hi => hList_getD p μ κ z₀ ev (i + 1) c (by omega) i (by omega)
  refine hensel_trunc G Zs hZ (oEv θ κ) hκ (fun i => oEv θ ((hList p c μ κ z₀ ev).getD i 0)) c
    (fun hc => ?_) (fun i hi1 hi => ?_)
  · rw [hstab 0 hc, hList_getD_last, if_pos rfl, φ_modByMonic _ μ _ hμ hφ, hz₀]
  · have hser : oSer (oEv θ) (hList p i μ κ z₀ ev) =
        PowerSeries.mk fun j => if j < i then oEv θ ((hList p c μ κ z₀ ev).getD j 0) else 0 := by
      ext j
      rw [coeff_oSer, PowerSeries.coeff_mk]
      split_ifs with hj
      · rw [hList_getD p μ κ z₀ ev i c (by omega) j hj]
      · rw [List.getD_eq_default _ _ (by rw [hList_length]; omega), map_zero]
    show oEv θ _ = _
    rw [hstab i hi, hList_getD_last, if_neg (by omega), φ_modByMonic _ μ _ hμ hφ, map_neg, map_mul,
      hev (i + 1) _ i (by omega), hser]

end Spec

end Risch.AlgC.M4.P6
