import Risch.JacK.LocalT6
import Risch.JacK.O2T6

/-!
# ADR 0027 K5 (T8, Step 8): the per-disc instances

Pair discs: equal zero polynomials on the two branches empty the disc (`step8_branches`); at a
conjugate pair `B = 0` makes `W` fixed by `σ` (`O2.map_sig_eq_of_coordB`), so the same applies.
Weierstrass discs: `W = W⁻` (`wdisc_step8_inst`, through `wdisc_step8`), with simple roots where
`v = 0` (`count_le_one_of_v_zero`, from validity and `f′(r)` a unit).
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- **Step 8 at a pair disc** (abstract over the branch value `y0` and the centre `c`): equal zero
polynomials on the two branches force the disc to be empty. -/
lemma two_ne_zero_of_norm {k : Type*} [NormedField k] (h : ‖(2 : k)‖ = 1) : (2 : k) ≠ 0 := by
  intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h

lemma step8_branches (hp2 : p ≠ 2) {U V : 𝕂[X]} {c y0 : 𝕂} (hy1 : ‖y0‖ = 1) {Wp Wm : 𝕂[X]}
    (hWp : Wp.roots = (U.roots.filter fun α => ‖α - c‖ < 1 ∧ ‖V.eval α - y0‖ < 1).map (fun α => α - c))
    (hWm : Wm.roots = (U.roots.filter fun α => ‖α - c‖ < 1 ∧ ‖V.eval α + y0‖ < 1).map (fun α => α - c))
    (heq : Wp = Wm) :
    U.roots.filter (fun α => ‖α - c‖ < 1 ∧ ‖V.eval α - y0‖ < 1) = 0 := by
  classical
  refine filter_eq_zero_of_map_eq (Pm := fun α => ‖α - c‖ < 1 ∧ ‖V.eval α + y0‖ < 1)
    (fun a _ (hp' : ‖a - c‖ < 1 ∧ ‖V.eval a - y0‖ < 1) (hm : ‖a - c‖ < 1 ∧ ‖V.eval a + y0‖ < 1) =>
      not_both_branches hp2 hy1 hp'.2 hm.2)
    (g := fun α => α - c) (fun x y h => by simpa using h) ?_
  rw [← hWp, ← hWm, heq]

namespace O2

variable {Q : QP2 p}

local notation "PSQ" => PowerSeries ℚ_[p]

/-- `B = 0` makes `W` fixed by `σ`. -/
lemma map_sig_eq_of_coordB {W : Polynomial Q.R} (hB : coordB W = 0) : W.map Q.sig = W := by
  have hrev : ∀ n, Q.sig (W.reverse.coeff n) = W.reverse.coeff n := by
    intro n
    have h0 : (Q.cv (W.reverse.coeff n) : ℚ_[p]) = 0 := by
      have := congrArg (PowerSeries.coeff n) hB
      rwa [coordB, PowerSeries.coeff_mk, map_zero] at this
    have hv : Q.cv (W.reverse.coeff n) = 0 := Subtype.ext h0
    apply Subtype.ext
    rw [Q.sig_apply (Q.coord_spec _), Q.coord_spec (W.reverse.coeff n), hv, map_zero, zero_mul,
      sub_zero, add_zero]
  have hσinj : Function.Injective Q.sig := fun x y hxy => by rw [← Q.sig_sig x, ← Q.sig_sig y, hxy]
  refine Polynomial.ext fun i => ?_
  rw [coeff_map]
  by_cases hi : i ≤ W.natDegree
  · have := hrev (W.natDegree - i)
    rwa [coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hi] at this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

end O2

open Classical in
/-- **A root of `u` with `v = 0` in a Weierstrass disc is simple** (validity, `f′(r)` a unit). -/
lemma count_le_one_of_v_zero {f : ℤ_[p][X]} (hfodd : Odd (f.map ψ).natDegree) {r : ℤ_[p]}
    (hu : IsUnit (f.derivative.eval r))
    {U V : 𝕂[X]} (hU0 : U ≠ 0) (hUV : U ∣ f.map ψ - V ^ 2) {α : 𝕂} (hα : ‖α - ψ r‖ < 1)
    (hV : V.eval α = 0) : U.roots.count α ≤ 1 := by
  by_contra h2
  push Not at h2
  rw [count_roots] at h2
  have hdvd : (X - C α) ^ 2 ∣ f.map ψ - V ^ 2 := ((le_rootMultiplicity_iff hU0).1 h2).trans hUV
  have hne : f.map ψ - V ^ 2 ≠ 0 := by
    intro h0
    have h0' : f.map ψ = V ^ 2 := sub_eq_zero.1 h0
    rw [h0', natDegree_pow] at hfodd
    exact Nat.not_even_iff_odd.2 hfodd ⟨V.natDegree, by ring⟩
  have h1 : 1 < (f.map ψ - V ^ 2).rootMultiplicity α := (le_rootMultiplicity_iff hne).2 hdvd
  obtain ⟨-, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).1 h1
  have hd' : (f.derivative.map ψ).eval α = 0 := by
    have e : (derivative (f.map ψ - V ^ 2)).eval α =
        (f.derivative.map ψ).eval α - 2 * V.eval α * (derivative V).eval α := by
      rw [derivative_sub, derivative_map, eval_sub, derivative_pow]
      simp only [eval_mul, eval_pow, eval_C, Nat.cast_ofNat]
      ring
    rw [IsRoot, e, hV] at hd
    simpa using hd
  have hr1 : ‖ψ r‖ ≤ 1 := by rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one _
  have hα1 : ‖α‖ ≤ 1 := norm_le_one_of_disc hr1 hα
  have hF := intPoly_map_zp f.derivative
  have hrd : rd ((f.derivative.map ψ).eval α) = rd ((f.derivative.map ψ).eval (ψ r)) := by
    rw [rd_eval hF hα1, rd_eval hF hr1, (rd_eq_iff hα1 hr1).2 hα]
  have hu1 : ‖(f.derivative.map ψ).eval (ψ r)‖ = 1 := by
    rw [eval_map, eval₂_hom, norm_algebraMap_zp]; exact PadicInt.isUnit_iff.1 hu
  rw [hd'] at hrd
  have := (rd_eq_zero_iff hu1.le).1 (by rw [← hrd]; exact (rd_eq_zero_iff (by simp)).2 (by simp))
  rw [hu1] at this
  exact lt_irrefl _ this

open Classical in
lemma roots_negP_map {W : ℤ_[p][X]} (hW : W.Monic) :
    ((negP W).map ψ).roots = (W.map ψ).roots.map (fun x => -x) := by
  rw [negP_map ψ hW, negP, roots_C_mul _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), roots_comp_neg_X]

open Classical in
/-- **Step 8 at a Weierstrass disc**: `W* = (W⁻)*` empties the disc. -/
theorem wdisc_step8_inst (hp2 : p ≠ 2) {f : ℤ_[p][X]} (hfodd : Odd (f.map ψ).natDegree) {r : ℤ_[p]}
    (hu : IsUnit (f.derivative.eval r)) {U V : 𝕂[X]} (hU : U.Monic) (hUV : U ∣ f.map ψ - V ^ 2)
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α) {W : ℤ_[p][X]} (hW : W.Monic)
    (hWr : (W.map ψ).roots = (U.roots.filter fun α => ‖α - ψ r‖ < 1).map V.eval)
    (heven : Even (U.roots.filter fun α => ‖α - ψ r‖ < 1).card)
    (hΔ : revPS W - revPS (negP W) = 0) :
    U.roots.filter (fun α => ‖α - ψ r‖ < 1) = 0 := by
  set D := U.roots.filter fun α => ‖α - ψ r‖ < 1
  have hWW : W = negP W := eq_of_revPS_eq (natDegree_negP W).symm (sub_eq_zero.1 hΔ)
  have hsym : (D.map V.eval).map (fun t => -t) = D.map V.eval := by
    rw [← hWr, ← roots_negP_map hW, ← hWW]
  have hmem : ∀ α ∈ D, α ∈ U.roots ∧ ‖α - ψ r‖ < 1 := fun α h => Multiset.mem_filter.1 h
  refine wdisc_step8 (two_ne_zero_of_norm (two_norm_one hp2)) hsym (F := fun α => (f.map ψ).eval α)
    (fun α hα => hF4 α (hmem α hα).1)
    (fun α hα α' hα' h => wdisc_inj hu (hmem α hα).2 (hmem α' hα').2 h)
    (fun α hα hv => (Multiset.count_le_of_le α (Multiset.filter_le _ _)).trans
      (count_le_one_of_v_zero hfodd hu hU.ne_zero hUV (hmem α hα).2 hv)) heven

/-- Symmetric `y`-values with `y² = F` and `F` injective on the disc: every point has `y = 0`. -/
lemma sym_all_zero {k : Type*} [Field k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {D : Multiset k}
    {V F : k → k} (hsym : (D.map V).map (fun t => -t) = D.map V)
    (hF4 : ∀ α ∈ D, V α ^ 2 = F α) (hinj : ∀ α ∈ D, ∀ α' ∈ D, F α = F α' → α = α') :
    ∀ α ∈ D, V α = 0 := by
  intro α hα
  by_contra hne
  have hm : -V α ∈ D.map V := by
    rw [← hsym]; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem V hα)
  obtain ⟨α', hα', he⟩ := Multiset.mem_map.1 hm
  have hF : F α = F α' := by rw [← hF4 α hα, ← hF4 α' hα', he, neg_sq]
  rw [← hinj α hα α' hα' hF] at he
  apply hne
  have : (2 : k) * V α = 0 := by linear_combination he
  exact (mul_eq_zero.1 this).resolve_left h2

open Classical in
/-- **Step 8 at `∞`**: `W* = (W⁻)*` empties the disc (no point has `y = 0`: `f*(z) = 0 = f*(0)` would
force `z = 0`). -/
theorem inf_step8_inst (hp2 : p ≠ 2) {fs : ℤ_[p][X]} (hfs0 : fs.eval 0 = 0)
    (hu : IsUnit (fs.derivative.eval 0)) {Ur Vr : 𝕂[X]}
    (hF4 : ∀ z ∈ Ur.roots, Vr.eval z ^ 2 = (fs.map ψ).eval z) (hnz : ∀ z ∈ Ur.roots, z ≠ 0)
    {W : ℤ_[p][X]} (hW : W.Monic)
    (hWr : (W.map ψ).roots = (Ur.roots.filter fun z => ‖z - ψ 0‖ < 1).map Vr.eval)
    (hΔ : revPS W - revPS (negP W) = 0) :
    Ur.roots.filter (fun z => ‖z - ψ 0‖ < 1) = 0 := by
  set D := Ur.roots.filter fun z => ‖z - ψ 0‖ < 1
  have hWW : W = negP W := eq_of_revPS_eq (natDegree_negP W).symm (sub_eq_zero.1 hΔ)
  have hsym : (D.map Vr.eval).map (fun t => -t) = D.map Vr.eval := by
    rw [← hWr, ← roots_negP_map hW, ← hWW]
  have hmem : ∀ z ∈ D, z ∈ Ur.roots ∧ ‖z - ψ 0‖ < 1 := fun z h => Multiset.mem_filter.1 h
  have hinj : ∀ z ∈ D, ∀ z' ∈ D, (fs.map ψ).eval z = (fs.map ψ).eval z' → z = z' :=
    fun z hz z' hz' h => wdisc_inj hu (hmem z hz).2 (hmem z' hz').2 h
  have hall := sym_all_zero (two_ne_zero_of_norm (two_norm_one hp2)) hsym
    (F := fun z => (fs.map ψ).eval z) (fun z hz => hF4 z (hmem z hz).1) hinj
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro z hz
  have hfz : (fs.map ψ).eval z = (fs.map ψ).eval (ψ 0) := by
    rw [← hF4 z (hmem z hz).1, hall z hz, eval_map, eval₂_hom, hfs0, map_zero]; ring
  have := wdisc_inj hu (hmem z hz).2 (by rw [sub_self, norm_zero]; exact zero_lt_one) hfz
  rw [map_zero] at this
  exact hnz z (hmem z hz).1 this

end Risch.JacK
