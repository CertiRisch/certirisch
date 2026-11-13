import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Risch.Jac.Disc.SpecMulti
import Risch.Jac.Disc.Trace

/-!
# Tiny Abel, part 9 (J2): the residue theorem through the trace, several discs

Discs `Uᵢ` (`i ∈ s`) with centres `xᵢ`, the `x̄ᵢ` pairwise distinct. In disc `i`: `tᵢ = x - xᵢ`, the
branch `Yᵢ` (`Yᵢ² = f(xᵢ + t)`), the poles of `φ` given by `Dᵢ` (distinguished in `tᵢ`, degree `eᵢ`),
and `Woᵢ` = the other discs' pole polynomials seen from `Uᵢ` (a unit there, with inverse `Woinvᵢ`).
`φ = (a + b y) / ∏ Dᵢ(x - xᵢ)`, so on `Uᵢ`, `φ = (aᵢ + bᵢYᵢ) Woinvᵢ / Dᵢ`.

**Theorem (`residue_multi`).** If `φ` is regular at `∞` (`Bnd g (∑ eᵢ) a b`) and on every `ιUᵢ`
(`aᵢ - bᵢYᵢ = Dᵢ vᵢ`), and `ω = H(x) dx/y` with `deg H ≤ g - 1`, then for every `j ≥ 1`
`∑ᵢ res_{Dᵢ^j} (ωᵢ ((aᵢ + bᵢYᵢ) Woinvᵢ)^j) = 0`.

Proof: per disc as for one disc (`ω (a + bY)^j ≡ 2 H Q_j` modulo terms with no residue); then the
sum of the local residues of the polynomial `N = 2 H Q_j` over `∏ gᵢ` (`gᵢ = Dᵢ(x - xᵢ)^j`) is the
global `resP (∏ gᵢ) N` by **Mathlib's partial fractions** (INF-6:
`eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow`, over `ℤ_p`; coprimality over `ℤ_p` from **the
resultant** (INF-9: `exists_mul_add_mul_eq_C_resultant`, `resultant_map_map`, `resultant_ne_zero`):
nonzero mod `p`, hence a unit). The global residue vanishes by degree.

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/ResidueMulti.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-! ### Translation invariance of `resP` -/

lemma coeff_comp_X_add_C_of_natDegree_le {R : Type*} [CommRing R] [IsDomain R] (P : R[X])
    (a : R) {n : ℕ} (h : P.natDegree ≤ n) : (P.comp (X + C a)).coeff n = P.coeff n := by
  have hq : (X + C a).natDegree = 1 := natDegree_X_add_C a
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_comp, hq, mul_one]; exact hlt)]
  · subst heq
    have := coeff_comp_degree_mul_degree (p := P) (q := X + C a) (by rw [hq]; exact one_ne_zero)
    rw [hq, mul_one] at this
    rw [this, (monic_X_add_C a).leadingCoeff, one_pow, mul_one]; rfl

/-- `resP` is invariant under the translation `x ↦ x + a`. -/
lemma resP_comp_X_add_C {R : Type*} [CommRing R] [IsDomain R] {W : R[X]} (hW : W.Monic)
    (N : R[X]) (a : R) : resP (W.comp (X + C a)) (N.comp (X + C a)) = resP W N := by
  have hq : (X + C a).natDegree = 1 := natDegree_X_add_C a
  have hWs : (W.comp (X + C a)).Monic := hW.comp (monic_X_add_C a) (by rw [hq]; exact one_ne_zero)
  have hdeg : (W.comp (X + C a)).natDegree = W.natDegree := by rw [natDegree_comp, hq, mul_one]
  have hN : N = N %ₘ W + W * (N /ₘ W) := (modByMonic_add_div N W).symm
  conv_lhs => rw [hN]
  rw [add_comp, mul_comp, resP_add, mul_comm, resP_mul_self hWs, add_zero]
  rcases Nat.eq_zero_or_pos W.natDegree with h0 | hpos
  · rw [resP_of_natDegree_eq_zero hWs (by rw [hdeg, h0]), resP_of_natDegree_eq_zero hW h0]
  have hW1 : W ≠ 1 := by rintro rfl; simp at hpos
  have hr : (N %ₘ W).natDegree < W.natDegree := natDegree_modByMonic_lt N hW hW1
  have hrs : ((N %ₘ W).comp (X + C a)).degree < (W.comp (X + C a)).degree := by
    rcases eq_or_ne ((N %ₘ W).comp (X + C a)) 0 with h0 | h0
    · rw [h0, degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_eq_bot.not.2 hWs.ne_zero)
    · exact degree_lt_degree (by rw [natDegree_comp, hq, mul_one, hdeg]; exact hr)
  rw [resP_def, (modByMonic_eq_self_iff hWs).2 hrs, hdeg, resP_def,
    coeff_comp_X_add_C_of_natDegree_le _ a (by omega)]

/-! ### Coprimality over `ℤ_p` from the resultant -/

/-- Monic polynomials over `ℤ_p` whose reductions are coprime are coprime over `ℤ_p`. -/
lemma isCoprime_of_map_red {V W : ℤ_[p][X]} (hV : V.Monic) (hW : W.Monic)
    (h : IsCoprime (V.map red) (W.map red)) : IsCoprime V W := by
  rcases Nat.eq_zero_or_pos V.natDegree with hV0 | hVpos
  · rw [eq_one_of_monic_natDegree_zero hV hV0]; exact isCoprime_one_left
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant V W le_rfl le_rfl
    (Or.inl hVpos.ne')
  have hr : red (V.resultant W) ≠ 0 := by
    rw [← resultant_map_map, ← hV.natDegree_map red, ← hW.natDegree_map red]
    exact resultant_ne_zero _ _ h
  have hu : IsUnit (V.resultant W) := by
    by_contra hnu
    exact hr ((toZMod_eq_zero_iff _).2 (by
      show _ ∈ Ideal.span {(p : ℤ_[p])}
      rw [← PadicInt.maximalIdeal_eq_span_p]; exact (IsLocalRing.mem_maximalIdeal _).2 hnu))
  obtain ⟨r', hr'⟩ := hu.exists_left_inv
  refine ⟨C r' * P, C r' * Q, ?_⟩
  calc C r' * P * V + C r' * Q * W = C r' * (V * P + W * Q) := by ring
    _ = 1 := by rw [hPQ, ← C_mul, hr', C_1]

/-- The pole polynomial of disc `i` in the global coordinate `x`. -/
noncomputable def Dx (x : ℤ_[p]) (D : ℤ_[p][X]) : ℤ_[p][X] := D.comp (X - C x)

lemma Dx_comp (x : ℤ_[p]) (D : ℤ_[p][X]) : (Dx x D).comp (X + C x) = D := by
  rw [Dx, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]

lemma Dx_monic {x : ℤ_[p]} {D : ℤ_[p][X]} (hD : D.Monic) : (Dx x D).Monic :=
  hD.comp (monic_X_sub_C x) (by rw [natDegree_X_sub_C]; exact one_ne_zero)

lemma Dx_map {x : ℤ_[p]} {D : ℤ_[p][X]} (hD : Dist D) :
    (Dx x D).map red = (X - C (red x)) ^ D.natDegree := by
  rw [Dx, map_comp, hD.map_red, Polynomial.map_sub, map_X, map_C, X_pow_comp]

lemma isCoprime_Dx {x y : ℤ_[p]} {D E : ℤ_[p][X]} (hD : Dist D) (hE : Dist E)
    (hxy : red x ≠ red y) : IsCoprime (Dx x D) (Dx y E) :=
  isCoprime_of_map_red (Dx_monic hD.1) (Dx_monic hE.1) (by
    rw [Dx_map hD, Dx_map hE]; exact isCoprime_X_sub_C_pow hxy _ _)

/-! ### The trace polynomials commute with translation -/

lemma tr_comp {R : Type*} [CommRing R] (a b f q : R[X]) (j : ℕ) :
    tr (a.comp q) (b.comp q) (f.comp q) j = ((tr a b f j).1.comp q, (tr a b f j).2.comp q) := by
  induction j with
  | zero => simp [tr]
  | succ j ih => simp only [tr, ih, add_comp, mul_comp]

/-! ### The theorem -/

/-- **The residue theorem through the trace, several discs.** -/
theorem residue_multi {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → ℤ_[p]}
    (hx : Set.InjOn (fun i => red (x i)) s) {g : ℕ} {f a b H : ℤ_[p][X]}
    (hf : Dle f (2 * g + 1)) (hH : Dle H ((g : ℤ) - 1))
    {D : ι → ℤ_[p][X]} (hD : ∀ i ∈ s, Dist (D i))
    (hab : Bnd g (∑ i ∈ s, (D i).natDegree : ℕ) a b)
    {Y Yinv Woinv v : ι → PowerSeries ℤ_[p]}
    (hY : ∀ i ∈ s, Y i ^ 2 = ((f.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]))
    (hYi : ∀ i ∈ s, Y i * Yinv i = 1)
    (hWo : ∀ i ∈ s, (((∏ k ∈ s.erase i, Dx (x k) (D k)).comp (X + C (x i)) : ℤ_[p][X]) :
      PowerSeries ℤ_[p]) * Woinv i = 1)
    (hι : ∀ i ∈ s, ((a.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) -
      ((b.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i = (D i : PowerSeries ℤ_[p]) * v i)
    (j : ℕ) (_hj : 1 ≤ j) :
    ∑ i ∈ s, res (D i ^ j) (toQ (((H.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv i) *
      toQ ((((a.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
        ((b.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i) * Woinv i) ^ j) = 0 := by
  set E := ∑ i ∈ s, (D i).natDegree
  set Q := (tr a b f j).2
  set N : ℤ_[p][X] := C 2 * H * Q
  set G : ι → ℤ_[p][X] := fun i => Dx (x i) (D i) ^ j
  have hGm : ∀ i ∈ s, (G i).Monic := fun i hi => (Dx_monic (hD i hi).1).pow j
  have hGc : (s : Set ι).Pairwise fun i k => IsCoprime (G i) (G k) := by
    intro i hi k hk hik
    exact (isCoprime_Dx (hD i hi) (hD k hk) (fun h => hik (hx hi hk h))).pow
  -- partial fractions (INF-6) with all exponents 1
  obtain ⟨q, r, hr, hN⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow N hGm hGc (fun _ => 1)
  simp only [pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one] at hN
  set rr : ι → ℤ_[p][X] := fun i => r i 0
  -- `G i ∣ N - rr i ∏_{k ≠ i} G k`
  have hdivN : ∀ i ∈ s, G i ∣ N - rr i * ∏ k ∈ s.erase i, G k := by
    intro i hi
    rw [hN, ← Finset.add_sum_erase s _ hi]
    have h1 : G i ∣ q * ∏ k ∈ s, G k := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
    have h2 : G i ∣ ∑ k ∈ s.erase i, rr k * ∏ l ∈ s.erase k, G l := by
      refine Finset.dvd_sum (fun k hk => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ?_) _)
      rw [Finset.mem_erase] at hk ⊢; exact ⟨fun h => hk.1 h.symm, hi⟩
    have he : q * ∏ k ∈ s, G k + (rr i * ∏ k ∈ s.erase i, G k +
        ∑ k ∈ s.erase i, rr k * ∏ l ∈ s.erase k, G l) - rr i * ∏ k ∈ s.erase i, G k =
        q * ∏ k ∈ s, G k + ∑ k ∈ s.erase i, rr k * ∏ l ∈ s.erase k, G l := by ring
    simpa only [rr, he] using dvd_add h1 h2
  -- the local residue at disc `i` is `resP (G i) (rr i)`
  have hloc : ∀ i ∈ s, res (D i ^ j)
      (toQ (((H.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv i) *
        toQ ((((a.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
          ((b.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i) * Woinv i) ^ j) =
      ((resP (G i) (rr i) : ℤ_[p]) : ℚ_[p]) := by
    intro i hi
    set sh := X + C (x i)
    have hDi := hD i hi
    have hDj := hDi.pow j
    -- the one-disc trace identity, shifted
    have hp := pow_branch (a.comp sh) (b.comp sh) (f.comp sh) (hY i hi) 1 (by ring) j
    have hm := pow_branch (a.comp sh) (b.comp sh) (f.comp sh) (hY i hi) (-1) (by ring) j
    simp only [one_mul, neg_mul, ← sub_eq_add_neg, tr_comp] at hp hm
    rw [hι i hi] at hm
    obtain ⟨S, hS⟩ := hdivN i hi
    have hGi : (G i).comp sh = D i ^ j := by simp only [G, pow_comp, Dx_comp, sh]
    have hNs : N.comp sh = (rr i).comp sh * ((∏ k ∈ s.erase i, Dx (x k) (D k)).comp sh) ^ j +
        D i ^ j * S.comp sh := by
      have := congrArg (fun P => P.comp sh) hS
      simp only [sub_comp, mul_comp] at this
      rw [← hGi, ← this]
      simp only [G, Finset.prod_pow, pow_comp]; ring
    have hNs' : N.comp sh = C 2 * H.comp sh * Q.comp sh := by
      simp only [N, mul_comp, C_comp]
    -- the numerator, as a power series
    have key : ((H.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv i *
        ((((a.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
          ((b.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i) * Woinv i) ^ j =
        ((rr i).comp sh : PowerSeries ℤ_[p]) +
          ((D i ^ j : ℤ_[p][X]) : PowerSeries ℤ_[p]) *
            ((((H.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv i * v i ^ j +
              (S.comp sh : PowerSeries ℤ_[p])) * Woinv i ^ j) := by
      have hW := hWo i hi
      have hNc := congrArg (fun P : ℤ_[p][X] => (P : PowerSeries ℤ_[p])) (hNs.symm.trans hNs')
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C]
        at hNc ⊢
      rw [show (PowerSeries.C (2 : ℤ_[p])) = 2 from map_ofNat _ 2] at hNc
      rw [mul_pow, hp]
      have hm' : ((D i : PowerSeries ℤ_[p]) * v i) ^ j =
          ((tr a b f j).1.comp sh : PowerSeries ℤ_[p]) -
            ((tr a b f j).2.comp sh : PowerSeries ℤ_[p]) * Y i := hm
      have hWj : ((((∏ k ∈ s.erase i, Dx (x k) (D k)).comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p])) ^ j *
          Woinv i ^ j = 1 := by rw [← mul_pow, hW, one_pow]
      linear_combination (-(((H.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p])) * Yinv i * Woinv i ^ j) * hm' +
        (2 * ((H.comp sh : ℤ_[p][X]) : PowerSeries ℤ_[p]) * ((tr a b f j).2.comp sh : PowerSeries ℤ_[p]) *
          Woinv i ^ j) * hYi i hi +
        - (Woinv i ^ j) * hNc + ((rr i).comp sh : PowerSeries ℤ_[p]) * hWj
    rw [← map_pow, ← map_mul, key, map_add, map_mul, toQ_coe, toQ_coe,
      res_add hDj (integral_ps _).growth ((integral_ps _).growth.mul_integral (integral_toQ _)),
      mul_comm (ps (D i ^ j)), res_mul_self hDj (integral_toQ _).growth, add_zero, res_ps hDj]
    congr 1
    rw [← hGi]
    exact resP_comp_X_add_C (hGm i hi) _ _
  rw [Finset.sum_congr rfl hloc, ← PadicInt.coe_sum]
  -- `∑ᵢ resP (G i) (rr i) = resP (∏ G) N = 0`
  have hprod : (∏ k ∈ s, G k).Monic := monic_prod_of_monic _ _ hGm
  have hsum : ∑ i ∈ s, resP (G i) (rr i) = resP (∏ k ∈ s, G k) N := by
    rw [hN, resP_add, resP_mul_self hprod, zero_add, resP_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Finset.mul_prod_erase s G hi, resP_mul_mul (hGm i hi) (monic_prod_of_monic _ _
      (fun k hk => hGm k (Finset.mem_of_mem_erase hk)))]
  rw [hsum]
  -- degree: `deg N ≤ jE - 2 < deg ∏ G - 1 = jE - 1`
  have hdegG : (∏ k ∈ s, G k).natDegree = j * E := by
    rw [natDegree_prod_of_monic _ _ hGm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    show (Dx (x i) (D i) ^ j).natDegree = _
    rw [(Dx_monic (hD i hi).1).natDegree_pow, Dx, natDegree_comp, natDegree_X_sub_C, mul_one]
  rcases Nat.eq_zero_or_pos (j * E) with h0 | hpos
  · rw [resP_of_natDegree_eq_zero hprod (by rw [hdegG, h0]), PadicInt.coe_zero]
  rw [resP_eq_zero_of_dle hprod (by rw [hdegG]; omega), PadicInt.coe_zero]
  rw [hdegG]
  have hQ := (tr_bnd hf hab j).2
  refine ((hH.C_mul 2).mul hQ).mono ?_
  push_cast; nlinarith

end Risch.Jac.Padic
