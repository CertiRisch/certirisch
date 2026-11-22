import Risch.AlgC.M1.ResAt
import Risch.Rational.NoInternalError
import Risch.GCInt.GIS9

/-!
# ADR 0054 stage P5 (M1⁰): M1-S13⁰ `resZero_iff`

On `J = red inp`, `g = g₀ + g_up` with `g₀ = H₀′ + P₀ + A₀/D₀` (rational Hermite, `decompose`) and
`g_up = h′ + G/D` (`hermOf`). At a finite place through `(α, β)` the residue of `g` is
`e·(A₀(α)/D₀′(α) + G(α, β)/D′(α))` (each term only at a root); at a place over `∞` the `yᵏ` terms
(`k ≥ 1`) have none (`res_inf_y`) and the rest are derivatives once `A₀ = 0`. The residue polynomials'
product formulas (`rt_isMono_iff`, `rMath_isMono_iff`) turn monomiality into `A₀ = 0` at the roots of
`D₀` and `G = 0` over the roots of `D`; places through every point (`exists_dplace`) give the converse.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Polynomial Laurent CompPoly
open scoped Differential Risch

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "tp" => CPolynomial.toPoly
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- **The rational part in a realization:** `g₀ = (Φ H₀)′ + (Φ ∫P₀)′ + A₀/D₀`. -/
lemma g0Val_decomp {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (R : AlgReal J Ck L) :
    g0Val R = ((R.toG hS).Φ₀ (Risch.decompose (g0Fn J hd)).1.toRatFunc +
      (R.toG hS).Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.Poly.antideriv (Risch.decompose (g0Fn J hd)).2.1))))′ +
      R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1))) / R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2))) := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  obtain ⟨hf, -, -, -, -⟩ := Risch.decompose_spec (g0Fn J hd)
  have hΦψ : ∀ q : ℚ[X], G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) q) = R.ψ (ι (mC q)) := fun q => by
    rw [G.Φ₀_algebraMap, R.ψ_algebraMap, aeval_map_algebraMap]; rfl
  have hg0 : g0Val R = G.Φ₀ (g0Fn J hd).toRatFunc := by
    rw [g0Val, RatFn.toRatFunc_def, map_div₀, G.Φ₀_algebraMap, G.Φ₀_algebraMap]; rfl
  have hP : G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.decompose (g0Fn J hd)).2.1)) =
      (G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.Poly.antideriv (Risch.decompose (g0Fn J hd)).2.1))))′ := by
    rw [← G.Φ₀_deriv]
    congr 1
    symm
    exact (Risch.ratDeriv_algebraMap _).trans (congrArg _ (Risch.derivative_antideriv _))
  rw [hg0, hf, map_add, map_add, map_div₀, G.Φ₀_deriv, map_add, hP, hΦψ, hΦψ]
  rw [hΦψ]

lemma lget_gOf_zero {J : AlgInput} (hlen : J.num.length ≤ J.C.n) (hn : 1 ≤ J.C.n) :
    lget (gOf J).c 0 = 0 := by
  have hu : (upper J).num.length ≤ J.C.n := by
    simp only [upper, List.length_cons, List.length_drop]; omega
  simp only [gOf, yreduce_eq, show (upper J).num.length - J.C.n = 0 by omega, List.range_zero,
    List.foldl_nil]
  rw [lget, getD_map_range _ _ (by omega)]
  simp [upper, lget]

/-- **The `y^{≥1}` part in a realization:** `g − g₀ = h′ + (Σ cₖ yᵏ)/D` for `hermOf`'s pieces, and the
`y⁰` coordinate of the remainder is a derivative. -/
lemma up_decomp {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    (R : AlgReal J Ck L) :
    R.gVal - g0Val R = ((R.toG hS).eVal (powB J.C.n) (hermOf J.C (gOf J)).h)′ +
      (∑ k ∈ Finset.range J.C.n, R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).r.c k)))) * R.y ^ k) /
        R.ψ (ι (mC (tp (hermOf J.C (gOf J)).r.d))) ∧
    R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).r.c 0))) / ι (mC (tp (hermOf J.C (gOf J)).r.d))) =
      -(R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).h.c 0))) / ι (mC (tp (hermOf J.C (gOf J)).h.d))))′ := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  have hh := checkHerm_hermOf J.C hS (gOf J) hd
  obtain ⟨hHval, -⟩ := herm_sound (C := (gin J).C) hh
  have hHL : G.eVal (powB J.C.n) (gOf J) = (G.eVal (powB J.C.n) (hermOf J.C (gOf J)).h)′ +
      G.eVal (powB J.C.n) (hermOf J.C (gOf J)).r := by
    have := congrArg G.toFF hHval
    rwa [map_add, G.toFF_deriv, G.toFF_val, G.toFF_val, G.toFF_val] at this
  have hsrc : G.eVal (powB J.C.n) (gOf J) = R.gVal - g0Val R := by
    rw [eVal_gOf (low_length_of_superM1 hS) G, AlgReal.gVal, g0Val]; rfl
  refine ⟨?_, ?_⟩
  · rw [← hsrc, hHL]
    erw [G.eVal_powB (hermOf J.C (gOf J)).r]
    rw [Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_div₀, div_mul_eq_mul_div]; rfl
  · obtain ⟨T, hT, hn2, hd2, -⟩ := infData_facts hS
    have hT0 : tp T ≠ 0 := by
      intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
    have hT' : superF (gin J).C = some T := hT
    have hmax : BasisFacts J.C (powB J.C.n) (mcPow J.C) := checkC01_basis (checkC01_mcPow J.C hS)
    set e := fun (b : BElt) (k : ℕ) => ι (mC (tp (lget b.c k))) / ι (mC (tp b.d))
    have hev : ∀ b : BElt, G.eVal (powB J.C.n) b = ∑ k ∈ Finset.range J.C.n, G.ψ (e b k) * G.y ^ k :=
      fun b => G.eVal_powB b
    have hder : (G.eVal (powB J.C.n) (hermOf J.C (gOf J)).h)′ = ∑ k ∈ Finset.range J.C.n,
        G.ψ (twD J.C.n k (tCk T) (e (hermOf J.C (gOf J)).h k)) * G.y ^ k := by
      rw [hev, map_sum]
      exact Finset.sum_congr rfl fun k _ =>
        G.deriv_mono hT' hT0 (show 1 ≤ (gin J).C.n from show 1 ≤ J.C.n by omega) _ k
    have hsum : ∑ k ∈ Finset.range J.C.n, G.ψ (e (gOf J) k) * G.y ^ k = ∑ k ∈ Finset.range J.C.n,
        G.ψ (twD J.C.n k (tCk T) (e (hermOf J.C (gOf J)).h k) + e (hermOf J.C (gOf J)).r k) * G.y ^ k := by
      rw [← hev, hHL, hder, hev, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [map_add, add_mul]
    have h0 := G.decomp_unique hmax hsum 0 (show 0 < (gin J).C.n from show 0 < J.C.n by omega)
    have hg0 : e (gOf J) 0 = 0 := by
      simp only [e, lget_gOf_zero hlen (by omega), CPolynomial.toPoly_zero, Polynomial.map_zero, map_zero,
        zero_div]
    rw [hg0, twD] at h0
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero] at h0
    have hr : e (hermOf J.C (gOf J)).r 0 = -ratDeriv (e (hermOf J.C (gOf J)).h 0) := by
      linear_combination -h0
    show G.ψ (e (hermOf J.C (gOf J)).r 0) = -(G.ψ (e (hermOf J.C (gOf J)).h 0))′
    rw [hr, map_neg, G.ψ_deriv]

/-- **A realization over `ℚ̄` exists** for a G5 curve. -/
lemma exists_algReal {inp : AlgInput} (hS : superM1 inp.C = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (_ : CharZero L), Nonempty (AlgReal inp (AlgebraicClosure ℚ) L) := by
  obtain ⟨L, i1, i2, i3, i4, ⟨G⟩⟩ := exists_gReal_of (inp := gin inp)
    (irreducible_of_checkEis inp.C _ (checkEis_eisOf inp.C hS) (AlgebraicClosure ℚ))
  exact ⟨L, i1, i2, i3, i4, ⟨⟨G.x, G.y, G.x_deriv, G.curve, G.const, G.constants, G.gen⟩⟩⟩

lemma upper_upper (J : AlgInput) : upper (upper J) = upper J := by
  simp [upper]

lemma gOf_upper (J : AlgInput) : gOf (upper J) = gOf J := by
  simp only [gOf, upper_upper]; rfl

lemma separable_map_of_squarefree {p : ℚ[X]} (h : Squarefree p) : (mC p).Separable :=
  ((PerfectField.separable_iff_squarefree).2 h).map

/-- **`resPolyQ` decided:** a monomial iff `A₀` vanishes at the roots of `D₀`. -/
lemma resPolyQ_iff {J : AlgInput} (hd : J.den ≠ 0) :
    isMonoZ (resPolyQ J) = true ↔ ∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
      (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α = 0 := by
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
  simp only [resPolyQ, dif_neg hd]
  by_cases h0 : (Risch.decompose (g0Fn J hd)).2.2.2.natDegree = 0
  · rw [if_pos h0]
    have hc : (tp (Risch.decompose (g0Fn J hd)).2.2.2).natDegree = 0 := by
      rw [← CPolynomial.natDegree_toPoly]; exact h0
    have hroots : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc, Polynomial.map_C, roots_C]
    rw [hroots]
    simp [isMonoZ]
  · rw [if_neg h0, isMonoZ_iff, Risch.Poly.toPoly_rtResultant _ _ (hdeg h0)]
    exact rt_isMono_iff (algebraMap ℚ Ck) _ _ (hdeg h0) (separable_map_of_squarefree hsq)

/-- **`resPoly` decided:** a monomial iff `G` vanishes at every point over the roots of `D`. -/
lemma resPoly_iff {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) {T : PQ}
    (hT : superF J.C = some T) :
    isMonoZ (resPoly (upper J)) = true ↔ ∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β = 0 := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T', hTT, hn2, -⟩ := infData_facts hS
  have hh := checkHerm_hermOf J.C hS (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hrd : tp (hermOf J.C (gOf J)).r.d ≠ 0 := by
    simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
    intro h0; exact hh.1.1.2 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  have hres : resPoly (upper J) = rPoly J.C.n T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c := by
    simp only [resPoly, show (upper J).C = J.C from rfl, hT, gOf_upper]
  rw [hres, isMonoZ_iff, toPoly_rPoly _ (by omega)]
  exact rMath_isMono_iff (algebraMap ℚ Ck) J.C.n (by omega) _ _ _ hrd (Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop))

lemma DPlace.res_fin_rat (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L) {T : PQ}
    (hT : superF inp.C = some T) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) (A : Ck[X])
    {D : Ck[X]} (hD : D.Separable) [DecidableEq Ck] :
    p.res (R.ψ (ι A) / R.ψ (ι D)) =
      if D.eval ((p.φ R.x).coeff 0) = 0 then (e : Ck) * A.eval ((p.φ R.x).coeff 0) /
        D.derivative.eval ((p.φ R.x).coeff 0) else 0 := by
  have h := DPlace.res_fin hS R p hT hx he hse 1 (fun _ => A) hD
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h
  exact h

lemma eq_zero_of_roots {A D : Ck[X]} (hD : D.Separable) (hA : ∀ α ∈ D.roots, A.eval α = 0)
    (hdeg : A.natDegree < D.natDegree) : A = 0 := by
  classical
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' A D.roots.toFinset
    (fun α hα => hA α (Multiset.mem_toFinset.1 hα)) ?_
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hD), ← (IsAlgClosed.splits D).natDegree_eq_card_roots]
  exact hdeg

lemma DPlace.res_x_pow (R : AlgReal inp Ck L) (p : DPlace Ck L) (i : ℕ) : p.res (R.x ^ i) = 0 := by
  have h : R.x ^ i = (algebraMap ℚ L ((i + 1 : ℕ) : ℚ)⁻¹ * R.x ^ (i + 1))′ := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, R.x_deriv]
    have h0 : (algebraMap ℚ L ((i + 1 : ℕ) : ℚ)⁻¹)′ = 0 := by
      rw [show algebraMap ℚ L ((i + 1 : ℕ) : ℚ)⁻¹ = algebraMap Ck L (((i + 1 : ℕ) : Ck)⁻¹) by simp, R.const]
    rw [h0, smul_zero, add_zero, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, smul_eq_mul, mul_one]
    rw [map_inv₀, map_natCast]
    have : ((i + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  rw [h, DPlace.res_deriv]

lemma DPlace.res_poly (R : AlgReal inp Ck L) (p : DPlace Ck L) (q : Ck[X]) : p.res (R.ψ (ι q)) = 0 := by
  rw [R.ψ_algebraMap, aeval_eq_sum_range, DPlace.res_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Algebra.smul_def, DPlace.res_const_mul, DPlace.res_x_pow, mul_zero]

variable {inp : AlgInput} in
/-- **(→) of M1-S13⁰ on `J`:** the root conditions give no residue at any place. -/
theorem res_zero_of_roots {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L)
    (hQ : ∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
      (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α = 0)
    (hU : ∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β = 0)
    (p : DPlace Ck L) : p.res R.gVal = 0 := by
  classical
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
  have hh := checkHerm_hermOf J.C hS (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hD0s : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).Separable := separable_map_of_squarefree hsq
  have hDrs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  have hD0' : mC (tp (Risch.decompose (g0Fn J hd)).2.2.2) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 hD0
  have hDr' : mC (tp (hermOf J.C (gOf J)).r.d) ≠ 0 := hDrs.ne_zero
  obtain ⟨hup, hr0⟩ := up_decomp hS hd hlen R
  have hgV : R.gVal = g0Val R + (R.gVal - g0Val R) := by ring
  rw [hgV, hup, g0Val_decomp hS hd R, DPlace.res_add, DPlace.res_add, DPlace.res_add, DPlace.res_deriv,
    DPlace.res_deriv, zero_add, zero_add]
  rcases DPlace.cases R p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · -- a finite place
    obtain ⟨hY0, hYn⟩ := DPlace.y_reg hS R p hT hx
    rw [DPlace.res_fin_rat hS R p hT hx he hse _ hD0s, DPlace.res_fin hS R p hT hx he hse _ _ hDrs]
    have hA : ∀ hroot : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).eval ((p.φ R.x).coeff 0) = 0,
        (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval ((p.φ R.x).coeff 0) = 0 := fun hroot =>
      hQ _ ((mem_roots hD0').2 hroot)
    have hG : ∀ hroot : (mC (tp (hermOf J.C (gOf J)).r.d)).eval ((p.φ R.x).coeff 0) = 0,
        ∑ k ∈ Finset.range J.C.n, (mC (tp (lget (hermOf J.C (gOf J)).r.c k))).eval ((p.φ R.x).coeff 0) *
          (p.φ R.y).coeff 0 ^ k = 0 := fun hroot => by
      have hmem : (p.φ R.y).coeff 0 ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval ((p.φ R.x).coeff 0)) :
          Ck[X]).roots) := by
        rw [mem_roots (X_pow_sub_C_ne_zero (by obtain ⟨_, _, hn2, _⟩ := infData_facts hS; omega) _)]
        simp [hYn]
      exact hU _ ((mem_roots hDr').2 hroot) _ hmem
    split_ifs with h1 h2 h2
    · rw [hA h1, hG h2]; simp
    · rw [hA h1]; simp
    · rw [hG h2]; simp
    · simp
  · -- over `∞`
    have hrat : p.res (R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1))) /
        R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)))) = 0 := by
      by_cases hc : (Risch.decompose (g0Fn J hd)).2.2.2.natDegree = 0
      · have hc' : (tp (Risch.decompose (g0Fn J hd)).2.2.2).natDegree = 0 := by
          rw [← CPolynomial.natDegree_toPoly]; exact hc
        rw [Polynomial.eq_C_of_natDegree_eq_zero hc', Polynomial.map_C, RatFunc.algebraMap_C, R.ψ_C,
          div_eq_mul_inv, mul_comm, ← map_inv₀, DPlace.res_const_mul]
        rw [DPlace.res_poly R p, mul_zero]
      · have hA0 : mC (tp (Risch.decompose (g0Fn J hd)).2.2.1) = 0 :=
          eq_zero_of_roots hD0s hQ (by rw [natDegree_map, natDegree_map]; exact hdeg hc)
        rw [hA0, map_zero, map_zero, zero_div]
        simp [DPlace.res, Laurent.res]
    rw [hrat, zero_add, Finset.sum_div, DPlace.res_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [mul_div_right_comm, ← map_div₀]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [pow_zero, mul_one, hr0, ← neg_one_mul, show (-1 : L) = algebraMap Ck L (-1) by simp,
        DPlace.res_const_mul, DPlace.res_deriv, mul_zero]
    · exact res_inf_y hS R p he hx hk1 (Finset.mem_range.1 hk) _

end Risch.AlgC.M1
