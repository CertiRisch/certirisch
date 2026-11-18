import Risch.Const.RealK
import Risch.Run.PowerSums

/-!
# ADR 0039 S9a (M1): the certificate over `K₀` is sound in every realization over `K₀`

`integralK_holds` (signed off as S9a, ADR 0039 Part 2; proved here): a certificate passing
`checkTowerIntegralK` is an elementary integral in every realization over `K₀`. No regularity, no
log-tower hypothesis. The proof is today's `integral_holds` with `ℚ ↦ K₀` and the cast
`algebraMap ℚ C` replaced by the realization's constant map `κ : K₀ →+* C`:

* `psListK_spec`, `esymmK_eq`, `powerSumsK_spec`: Newton's identities and Vieta over `K₀`, read
  through `κ` (`psList_spec`, `esymmQ_eq`, `powerSumsQ_spec` with `ℚ ↦ K₀`);
* `contribK_sound`: the per-root-sum lemma (`contribG_sound`) for a root sum passing `rootOkC`,
  under any differential ring hom `ψ` with `ψ ∘ ι = algebraMap C L ∘ κ`;
* `checkTowerIntegralK_sound_gen`: S14′'s identity over `K₀`.
-/

namespace Risch.S2

open Risch Risch.Run Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

universe u

/-! ## Newton's identities and Vieta over `K₀`, through `κ` -/

section PS

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

theorem length_psListK (e : ℕ → K₀) (n : ℕ) : ∀ k, (psListK e n k).length = k
  | 0 => rfl
  | k + 1 => by simp [psListK, length_psListK e n k]

/-- **The list is the power sums**, read through `κ` (`psList_spec` with `ℚ ↦ K₀`). -/
theorem psListK_spec {C : Type*} [Field C] (κ : K₀ →+* C) (s : Multiset C) (e : ℕ → K₀) (n : ℕ)
    (hn : s.card = n) (he : ∀ i, κ (e i) = s.esymm i) :
    ∀ k j, j < k → κ ((psListK e n k).getD j 0) = mpsum s j
  | 0, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    have ih := psListK_spec κ s e n hn he k
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · rw [psListK, List.getD_append _ _ 0 j (by rw [length_psListK]; exact hjk)]
      exact ih j hjk
    · rw [psListK, List.getD_append_right _ _ 0 j (by rw [length_psListK]), length_psListK,
        Nat.sub_self, List.getD_cons_zero, psNextK]
      by_cases hk : j = 0
      · subst hk
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        show κ (n : K₀) = (s.map (fun x => x ^ 0)).sum
        simp [hn]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), mpsum_newton s j (Nat.pos_of_ne_zero hk)]
        rw [map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, he, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [map_mul, map_mul, map_pow, map_neg, map_one, he, ih (j - i) (by omega)]
        · exact map_zero κ

/-- **Vieta over `K₀`**: through `κ`, `esymmK r i` is the `i`-th elementary symmetric function of
the roots of `r` in an algebraically closed `C`, for `i ≤ deg r` (`esymmQ_eq` with `ℚ ↦ K₀`). -/
theorem esymmK_eq {C : Type*} [Field C] [IsAlgClosed C] (κ : K₀ →+* C) (r : Poly K₀) (hr : r ≠ 0)
    (i : ℕ) (hi : i ≤ r.natDegree) :
    κ (esymmK r i) = ((CompPoly.CPolynomial.toPoly r).map κ).roots.esymm i := by
  set rp := CompPoly.CPolynomial.toPoly r with hrp
  have hrp0 : rp ≠ 0 := by
    rw [hrp, Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]; exact hr
  have hnd : rp.natDegree = r.natDegree := (CompPoly.CPolynomial.natDegree_toPoly _).symm
  set P := rp.map κ
  have hdeg : P.natDegree = rp.natDegree := natDegree_map_eq_of_injective κ.injective _
  have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hv := coeff_eq_esymm_roots_of_card hcard (k := rp.natDegree - i) (by omega)
  rw [hdeg, show rp.natDegree - (rp.natDegree - i) = i by omega, coeff_map,
    leadingCoeff_map_of_injective κ.injective] at hv
  have hlc : κ rp.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hrp0)
  have hci : r.coeff (r.natDegree - i) = rp.coeff (rp.natDegree - i) := by
    rw [hnd, hrp, CompPoly.CPolynomial.coeff_toPoly]
  have hlc' : r.leadingCoeff = rp.leadingCoeff := by
    rw [hrp, CompPoly.CPolynomial.leadingCoeff_toPoly]
  rw [esymmK, ite_eq_left_iff.mpr (fun h => absurd hi h), hci, hlc']
  have h1 : ((-1 : C) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
  rw [map_div₀, map_mul, map_pow, map_neg, map_one, hv, div_eq_iff hlc]
  linear_combination (P.roots.esymm i * κ rp.leadingCoeff) * h1

/-- **The computed power sums over `K₀` are the sums over the roots**, through `κ`
(`powerSumsQ_spec` with `ℚ ↦ K₀`), for `j < deg r`. -/
theorem powerSumsK_spec {C : Type*} [Field C] [IsAlgClosed C] (κ : K₀ →+* C) (r : Poly K₀)
    (hr : r ≠ 0) (j : ℕ) (hj : j < r.natDegree) :
    κ ((powerSumsK r).getD j 0) = mpsum ((CompPoly.CPolynomial.toPoly r).map κ).roots j := by
  have hnd : (CompPoly.CPolynomial.toPoly r).natDegree = r.natDegree :=
    (CompPoly.CPolynomial.natDegree_toPoly _).symm
  have hcard : ((CompPoly.CPolynomial.toPoly r).map κ).roots.card = r.natDegree := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits _), natDegree_map_eq_of_injective κ.injective,
      hnd]
  refine psListK_spec κ _ _ _ hcard (fun i => ?_) _ _ hj
  by_cases hi : i ≤ r.natDegree
  · exact esymmK_eq κ r hr i hi
  · rw [esymmK, ite_eq_right_iff.mpr (fun h => absurd h hi), Multiset.esymm,
      Multiset.powersetCard_eq_empty _ (by omega)]
    simp

end PS

/-! ## The per-root-sum lemma over `K₀` -/

section Sound

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
  {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
  {L : Type*} [Field L] [CharZero L] [Differential L]
  {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [DecidableEq C]

/-- **The per-root-sum lemma over `K₀`** (`contribG_sound` with `ℚ ↦ K₀`): a root sum passing
`rootOkC ι` contributes the sum over the distinct roots `α ∈ C` of `R` (mapped by `κ`) of
`α·logDeriv S(α)`, under any differential ring hom `ψ : K →+* L` with `ψ ∘ ι = algebraMap C L ∘ κ`. -/
theorem contribK_sound (ι : K₀ →+* K) (κ : K₀ →+* C) (ψ : K →+* L) (hψ : ∀ x, ψ x′ = (ψ x)′)
    (hcomp : ∀ c, ψ (ι c) = algebraMap C L (κ c))
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (rs : RootSumC K₀ K) (h : rootOkC ι rs = true) :
    ψ (contribK ι rs) =
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map κ).roots.toFinset,
        algebraMap C L α * Differential.logDeriv ((pm ψ rs.S).eval (algebraMap C L α)) := by
  simp only [rootOkC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR0, hdeg⟩, -⟩, hsq⟩, hB⟩, he⟩, hg⟩, hinv⟩, hred⟩ := h
  set Rq := CompPoly.CPolynomial.toPoly rs.R with hRq
  set n := rs.R.natDegree
  have hRq0 : Rq ≠ 0 := by
    rw [hRq, Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]; exact hR0
  have hnq : Rq.natDegree = n := (CompPoly.CPolynomial.natDegree_toPoly _).symm
  have hQL : (algebraMap C L).comp κ = ψ.comp ι := RingHom.ext fun c => (hcomp c).symm
  have hRpm : pm ψ (CompPoly.CPolynomial.mapRingHom ι rs.R) = Rq.map ((algebraMap C L).comp κ) := by
    rw [pm, CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.map_map, hQL]
  have hroot : ∀ α ∈ (Rq.map κ).roots,
      (pm ψ (CompPoly.CPolynomial.mapRingHom ι rs.R)).eval (algebraMap C L α) = 0 := by
    intro α hα
    have hP : Rq.map κ ≠ 0 := (Polynomial.map_ne_zero_iff κ.injective).mpr hRq0
    have h0 : (Rq.map κ).eval α = 0 := ((mem_roots hP).mp hα).eq_zero
    rw [hRpm, ← Polynomial.map_map, eval_map, eval₂_at_apply, h0, map_zero]
  have hsep : Rq.Separable := by
    refine ⟨CompPoly.CPolynomial.toPoly rs.u, CompPoly.CPolynomial.toPoly rs.v, ?_⟩
    have := congrArg CompPoly.CPolynomial.toPoly hsq
    rwa [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.derivative_toPoly,
      CompPoly.CPolynomial.toPoly_one] at this
  have hnodup := nodup_roots (hsep.map (f := κ))
  have hψB : ψ rs.B ≠ 0 := (map_ne_zero ψ).mpr hB
  have hpt : ∀ α ∈ (Rq.map κ).roots,
      algebraMap C L α * Differential.logDeriv ((pm ψ rs.S).eval (algebraMap C L α)) =
        (pm ψ rs.g).eval (algebraMap C L α) / (ψ (ι rs.e) * ψ rs.B) := by
    intro α hα
    have hr := hroot α hα
    have h1 := congrArg (fun p => (pm ψ p).eval (algebraMap C L α)) hinv
    simp only [pm_sub, pm_mul, pm_C, eval_sub, eval_mul, eval_C, hr, zero_mul] at h1
    have h2 := congrArg (fun p => (pm ψ p).eval (algebraMap C L α)) hred
    simp only [pm_mul, pm_add, pm_C, pm_X, eval_mul, eval_add, eval_C, eval_X, hr,
      zero_mul, add_zero] at h2
    have hSA : (pm ψ rs.S).eval (algebraMap C L α) * (pm ψ rs.A).eval (algebraMap C L α) =
        ψ rs.B := sub_eq_zero.mp h1
    have hS : (pm ψ rs.S).eval (algebraMap C L α) ≠ 0 := fun h0 => hψB (by rw [← hSA, h0, zero_mul])
    have hdz : pm ψ (dz rs.S) = Differential.mapCoeffs (pm ψ rs.S) := by
      rw [dz, pm_polyDM ψ hψ, pm_zero]
      ext i
      simp [Differential.implicitDeriv, Differential.coeff_mapCoeffs]
    have hd : ((pm ψ rs.S).eval (algebraMap C L α))′ = (pm ψ (dz rs.S)).eval (algebraMap C L α) := by
      rw [hdz]; exact deriv_eval_of_const _ (hconst α)
    have heL : ψ (ι rs.e) ≠ 0 := (map_ne_zero ψ).mpr ((map_ne_zero ι).mpr he)
    rw [Differential.logDeriv, hd, mul_div_assoc', div_eq_div_iff hS (mul_ne_zero heL hψB), ← hSA,
      ← h2]
    ring
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup]
  rw [Multiset.map_congr rfl hpt]
  rw [contribK, map_div₀, map_mul, map_sum]
  rw [Multiset.sum_map_div]
  congr 1
  have hgdeg : (pm ψ rs.g).natDegree < n := by
    rw [natDegree_pm]
    rcases hg with h0 | h0
    · rw [h0]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg
    · exact h0
  have hsum : ∀ α, (pm ψ rs.g).eval (algebraMap C L α) =
      ∑ j ∈ Finset.range n, ψ (rs.g.coeff j) * algebraMap C L α ^ j := fun α => by
    rw [eval_eq_sum_range' hgdeg]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_pm]
  rw [Multiset.map_congr rfl fun α _ => hsum α, Multiset.sum_map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [map_mul, Multiset.sum_map_mul_left, mul_comm]
  congr 1
  have hps := powerSumsK_spec κ rs.R hR0 j hj
  rw [hcomp, hps, mpsum, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, map_pow]
  rfl

end Sound

/-! ## S14′ over `K₀`, and S9a -/

section Cert

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **S14′ over `K₀`, for any differential ring hom** with `ψ ∘ LvlK.cst n = algebraMap C L ∘ κ`. -/
theorem checkTowerIntegralK_sound_gen {L : Type*} [Field L] [CharZero L] [Differential L]
    {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [DecidableEq C] {n : ℕ}
    {T : TowerK K₀ n}
    {f : LvlK K₀ n} (c : TowerIntegralCertK T f) (h : checkTowerIntegralK T f c = true)
    (κ : K₀ →+* C) (ψ : LvlK K₀ n →+* L) (hψ : ∀ a, ψ (T.D a) = (ψ a)′)
    (hcomp : ∀ c, ψ (LvlK.cst n c) = algebraMap C L (κ c))
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) :
    ψ f = (ψ c.v)′ +
      (c.logs.map fun cu => ψ (LvlK.cst n cu.1) * Differential.logDeriv (ψ cu.2)).sum +
      (c.roots.map fun rs =>
        ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map κ).roots.toFinset,
          algebraMap C L α * Differential.logDeriv
            (((CompPoly.CPolynomial.toPoly rs.S).map ψ).eval (algebraMap C L α))).sum := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  simp only [checkTowerIntegralK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨-, hroots⟩, hf⟩ := h
  refine (congrArg ψ hf).trans ?_
  rw [map_add, map_add, hψ, map_list_sum, map_list_sum, List.map_map, List.map_map]
  rw [List.map_congr_left (f := ⇑ψ ∘ contribK (LvlK.cst n))
    fun rs hrs => contribK_sound (LvlK.cst n) κ ψ hψ hcomp hconst rs (hroots rs hrs)]
  congr 2
  congr 1
  refine List.map_congr_left fun cu _ => ?_
  simp [map_div₀, hψ, Differential.logDeriv]

/-- **S9a (proved, M1).** The certificate over `K₀` is sound in every realization over `K₀`: a
checked certificate is an elementary integral (S14′ over `K₀`; `checkTowerIntegralK_sound_gen`
with `rootOkC`/`contribK` and `κ`-coefficients). No regularity, no log-tower hypothesis. -/
theorem integralK_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n}
    (c : TowerIntegralCertK T f) (h : checkTowerIntegralK T f c = true) (ρ : RealizationK T C L) :
    HasElementaryIntegral L (ρ.ρ f) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hc := checkTowerIntegralK_sound_gen c h ρ.κ ρ.ρ ρ.deriv ρ.cst ρ.const
  let ev : RootSumC K₀ (LvlK K₀ n) → C → L × L := fun rs α =>
    (algebraMap C L α, ((CompPoly.CPolynomial.toPoly rs.S).map ρ.ρ).eval (algebraMap C L α))
  let sR : RootSumC K₀ (LvlK K₀ n) → Finset C := fun rs =>
    ((CompPoly.CPolynomial.toPoly rs.R).map ρ.κ).roots.toFinset
  let l : List (L × L) := c.logs.map (fun cu => (ρ.ρ (LvlK.cst n cu.1), ρ.ρ cu.2)) ++
    c.roots.flatMap fun rs => (sR rs).toList.map (ev rs)
  refine hasElementaryIntegral_of_list _ (ρ.ρ c.v) l ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨cu, -, rfl⟩ := List.mem_map.mp hp
      show (ρ.ρ (LvlK.cst n cu.1))′ = 0
      rw [ρ.cst]
      exact ρ.const _
    · obtain ⟨rs, -, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨α, -, rfl⟩ := List.mem_map.mp hp
      exact ρ.const α
  · rw [hc, add_assoc]
    congr 1
    simp only [l, List.map_append, List.sum_append, List.map_map]
    congr 1
    induction c.roots with
    | nil => rfl
    | cons rs rest ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih,
        List.map_map, Finset.sum_map_toList]
      rfl

end Cert

end Risch.S2
