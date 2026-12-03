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
lemma g0Val_decomp_of {J : AlgInput} [Fact (Irreducible (gin J).C.toPolyK)] (hd : J.den ≠ 0) (R : AlgReal J Ck L)
    (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = J.C.n) :
    g0Val R = ((R.toGd hdeg).Φ₀ (Risch.decompose (g0Fn J hd)).1.toRatFunc +
      (R.toGd hdeg).Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.Poly.antideriv (Risch.decompose (g0Fn J hd)).2.1))))′ +
      R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1))) / R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2))) := by
  set G := R.toGd hdeg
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


/-- **The rational part in a realization:** `g₀ = (Φ H₀)′ + (Φ ∫P₀)′ + A₀/D₀`. -/
lemma g0Val_decomp {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (R : AlgReal J Ck L) :
    g0Val R = ((R.toG hS).Φ₀ (Risch.decompose (g0Fn J hd)).1.toRatFunc +
      (R.toG hS).Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.Poly.antideriv (Risch.decompose (g0Fn J hd)).2.1))))′ +
      R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1))) / R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2))) := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  exact g0Val_decomp_of hd R (R.deg hS)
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
lemma up_decomp_of {J : AlgInput} {T₀ : PQ} (hT₀ : superF J.C = some T₀) (hsq₀ : Squarefree (tp T₀))
    (hd₀ : 1 ≤ T₀.natDegree) [hF : Fact (Irreducible J.C.toPolyK)] (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    (R : AlgReal J Ck L) (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = J.C.n) :
    R.gVal - g0Val R = ((R.toGd hdeg).eVal (powB J.C.n) (hermOf J.C (gOf J)).h)′ +
      (∑ k ∈ Finset.range J.C.n, R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).r.c k)))) * R.y ^ k) /
        R.ψ (ι (mC (tp (hermOf J.C (gOf J)).r.d))) ∧
    R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).r.c 0))) / ι (mC (tp (hermOf J.C (gOf J)).r.d))) =
      -(R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).h.c 0))) / ι (mC (tp (hermOf J.C (gOf J)).h.d))))′ := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := hF
  set G := R.toGd hdeg
  have hh := checkHerm_hermOf_of hT₀ hsq₀ hd₀ (gOf J) hd
  obtain ⟨hHval, -⟩ := herm_sound (C := (gin J).C) hh
  have hHL : G.eVal (powB J.C.n) (gOf J) = (G.eVal (powB J.C.n) (hermOf J.C (gOf J)).h)′ +
      G.eVal (powB J.C.n) (hermOf J.C (gOf J)).r := by
    have := congrArg G.toFF hHval
    rwa [map_add, G.toFF_deriv, G.toFF_val, G.toFF_val, G.toFF_val] at this
  have hsrc : G.eVal (powB J.C.n) (gOf J) = R.gVal - g0Val R := by
    have hv : J.C.low.length = J.C.n := by
      obtain ⟨hV, -, -⟩ := superF_valid hT₀
      simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV
      exact hV.2
    rw [eVal_gOf hv G, AlgReal.gVal, g0Val]; rfl
  refine ⟨?_, ?_⟩
  · rw [← hsrc, hHL]
    erw [G.eVal_powB (hermOf J.C (gOf J)).r]
    rw [Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_div₀, div_mul_eq_mul_div]; rfl
  · obtain ⟨T, hT⟩ : ∃ T, superF J.C = some T := ⟨T₀, hT₀⟩
    have hTT : T = T₀ := Option.some.inj (hT.symm.trans hT₀)
    have hn2 : 2 ≤ J.C.n := two_le_n_of_superF hT
    have hd2 : 1 ≤ T.natDegree := by rw [hTT]; exact hd₀
    have hT0 : tp T ≠ 0 := by
      intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
    have hT' : superF (gin J).C = some T := hT
    have hmax : BasisFacts J.C (powB J.C.n) (mcPow J.C) := checkC01_basis (checkC01_mcPow_of hT)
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

lemma up_decomp {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    (R : AlgReal J Ck L) :
    R.gVal - g0Val R = ((R.toG hS).eVal (powB J.C.n) (hermOf J.C (gOf J)).h)′ +
      (∑ k ∈ Finset.range J.C.n, R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).r.c k)))) * R.y ^ k) /
        R.ψ (ι (mC (tp (hermOf J.C (gOf J)).r.d))) ∧
    R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).r.c 0))) / ι (mC (tp (hermOf J.C (gOf J)).r.d))) =
      -(R.ψ (ι (mC (tp (lget (hermOf J.C (gOf J)).h.c 0))) / ι (mC (tp (hermOf J.C (gOf J)).h.d))))′ := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T, hT, hsq⟩ := squarefree_of_superM1 hS
  obtain ⟨T', hT', -, hd2, -⟩ := infData_facts hS
  rw [hT] at hT'; obtain rfl := Option.some.inj hT'
  exact up_decomp_of hT hsq (by omega) hd hlen R (R.deg hS)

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
lemma resPoly_iff_of {J : AlgInput} {T : PQ} (hT : superF J.C = some T) (hsq : Squarefree (tp T))
    (hd1 : 1 ≤ T.natDegree) [Fact (Irreducible J.C.toPolyK)] (hd : J.den ≠ 0) :
    isMonoZ (resPoly (upper J)) = true ↔ ∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β = 0 := by
  have hn2 : 2 ≤ J.C.n := two_le_n_of_superF hT
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hrd : tp (hermOf J.C (gOf J)).r.d ≠ 0 := by
    simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
    intro h0; exact hh.1.1.2 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  have hres : resPoly (upper J) = rPoly J.C.n T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c := by
    simp only [resPoly, show (upper J).C = J.C from rfl, hT, gOf_upper]
  rw [hres, isMonoZ_iff, toPoly_rPoly _ (by omega)]
  exact rMath_isMono_iff (algebraMap ℚ Ck) J.C.n (by omega) _ _ _ hrd (Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop))

/-- **`resPoly` decided:** a monomial iff `G` vanishes at every point over the roots of `D`. -/
lemma resPoly_iff {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) {T : PQ}
    (hT : superF J.C = some T) :
    isMonoZ (resPoly (upper J)) = true ↔ ∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β = 0 := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T₀, hT₀, hsq₀⟩ := squarefree_of_superM1 hS
  obtain ⟨T₁, hT₁, -, hd₂, -⟩ := infData_facts hS
  rw [hT₀] at hT₁; obtain rfl := Option.some.inj hT₁
  rw [hT] at hT₀; obtain rfl := Option.some.inj hT₀
  exact resPoly_iff_of hT hsq₀ (by omega) hd

lemma DPlace.res_fin_rat_of {inp : AlgInput} (R : AlgReal inp Ck L)
    (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n) [Fact (Irreducible (gin inp).C.toPolyK)]
    (p : DPlace Ck L) {T : PQ}
    (hT : superF inp.C = some T) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) (A : Ck[X])
    {D : Ck[X]} (hD : D.Separable) [DecidableEq Ck] :
    p.res (R.ψ (ι A) / R.ψ (ι D)) =
      if D.eval ((p.φ R.x).coeff 0) = 0 then (e : Ck) * A.eval ((p.φ R.x).coeff 0) /
        D.derivative.eval ((p.φ R.x).coeff 0) else 0 := by
  have h := DPlace.res_fin_of R hdeg p hT hx he hse 1 (fun _ => A) hD
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h
  exact h


lemma DPlace.res_fin_rat {inp : AlgInput} (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L) {T : PQ}
    (hT : superF inp.C = some T) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) (A : Ck[X])
    {D : Ck[X]} (hD : D.Separable) [DecidableEq Ck] :
    p.res (R.ψ (ι A) / R.ψ (ι D)) =
      if D.eval ((p.φ R.x).coeff 0) = 0 then (e : Ck) * A.eval ((p.φ R.x).coeff 0) /
        D.derivative.eval ((p.φ R.x).coeff 0) else 0 := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  exact DPlace.res_fin_rat_of R (R.deg hS) p hT hx he hse A hD
lemma eq_zero_of_roots {A D : Ck[X]} (hD : D.Separable) (hA : ∀ α ∈ D.roots, A.eval α = 0)
    (hdeg : A.natDegree < D.natDegree) : A = 0 := by
  classical
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' A D.roots.toFinset
    (fun α hα => hA α (Multiset.mem_toFinset.1 hα)) ?_
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hD), ← (IsAlgClosed.splits D).natDegree_eq_card_roots]
  exact hdeg

lemma DPlace.res_x_pow {inp : AlgInput} (R : AlgReal inp Ck L) (p : DPlace Ck L) (i : ℕ) : p.res (R.x ^ i) = 0 := by
  have h : R.x ^ i = (algebraMap ℚ L ((i + 1 : ℕ) : ℚ)⁻¹ * R.x ^ (i + 1))′ := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, R.x_deriv]
    have h0 : (algebraMap ℚ L ((i + 1 : ℕ) : ℚ)⁻¹)′ = 0 := by
      rw [show algebraMap ℚ L ((i + 1 : ℕ) : ℚ)⁻¹ = algebraMap Ck L (((i + 1 : ℕ) : Ck)⁻¹) by simp, R.const]
    rw [h0, smul_zero, add_zero, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, smul_eq_mul, mul_one]
    rw [map_inv₀, map_natCast]
    have : ((i + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  rw [h, DPlace.res_deriv]

lemma DPlace.res_poly {inp : AlgInput} (R : AlgReal inp Ck L) (p : DPlace Ck L) (q : Ck[X]) : p.res (R.ψ (ι q)) = 0 := by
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

variable {inp : AlgInput} in
/-- **The residue of `g` at a finite place**, in terms of `A₀/D₀` and `G/D`. -/
lemma res_gVal_fin_of {J : AlgInput} {T₀ : PQ} (hT₀ : superF J.C = some T₀) (hsq₀ : Squarefree (tp T₀))
    (hd₀ : 1 ≤ T₀.natDegree) [hF : Fact (Irreducible J.C.toPolyK)] (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L)
    (hdegR : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = J.C.n) (p : DPlace Ck L)
    (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) [DecidableEq Ck] :
    p.res R.gVal =
      (if (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).eval ((p.φ R.x).coeff 0) = 0 then
        (e : Ck) * (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval ((p.φ R.x).coeff 0) /
          (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).derivative.eval ((p.φ R.x).coeff 0) else 0) +
      (if (mC (tp (hermOf J.C (gOf J)).r.d)).eval ((p.φ R.x).coeff 0) = 0 then
        (e : Ck) * gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
          ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0) /
          (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval ((p.φ R.x).coeff 0) else 0) := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := hF
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
  have hh := checkHerm_hermOf_of hT₀ hsq₀ hd₀ (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hD0s : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).Separable := separable_map_of_squarefree hsq
  have hDrs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  obtain ⟨hup, -⟩ := up_decomp_of hT₀ hsq₀ hd₀ hd hlen R hdegR
  have hgV : R.gVal = g0Val R + (R.gVal - g0Val R) := by ring
  rw [hgV, hup, g0Val_decomp_of hd R hdegR, DPlace.res_add, DPlace.res_add, DPlace.res_add, DPlace.res_deriv,
    DPlace.res_deriv, zero_add, zero_add, DPlace.res_fin_rat_of R hdegR p hT hx he hse _ hD0s,
    DPlace.res_fin_of R hdegR p hT hx he hse _ _ hDrs]
  rfl

variable {inp : AlgInput} in
/-- **(←) of M1-S13⁰ on `J`:** zero residues at the places through every point give the root
conditions. -/
theorem roots_of_res_zero_of {J : AlgInput} {T₀ : PQ} (hT₀ : superF J.C = some T₀) (hsq₀ : Squarefree (tp T₀))
    (hd₀ : 1 ≤ T₀.natDegree) [hF : Fact (Irreducible J.C.toPolyK)] (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L) (hirr : Irreducible R.fK)
    (hdegR : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = J.C.n) (hres : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    (∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
      (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α = 0) ∧
    (∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β = 0) := by
  classical
  haveI : Fact (Irreducible (gin J).C.toPolyK) := hF
  have hn2 : 2 ≤ J.C.n := two_le_n_of_superF hT₀
  have hn : 0 < J.C.n := by omega
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn J hd)
  have hh := checkHerm_hermOf_of hT₀ hsq₀ hd₀ (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hD0s : (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).Separable := separable_map_of_squarefree hsq
  have hDrs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  obtain ⟨-, hr0⟩ := up_decomp_of hT₀ hsq₀ hd₀ hd hlen R hdegR
  set A0 := mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)
  set D0 := mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)
  set Dr := mC (tp (hermOf J.C (gOf J)).r.d)
  set c : ℕ → Ck[X] := fun k => mC (tp (lget (hermOf J.C (gOf J)).r.c k))
  -- at a point `(α, β)`: a place, and its residue
  have hpt : ∀ α β : Ck, β ^ J.C.n = (tCk (Ck := Ck) T).eval α →
      (if D0.eval α = 0 then A0.eval α / D0.derivative.eval α else 0) +
        (if Dr.eval α = 0 then gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
          Dr.derivative.eval α else 0) = 0 ∧
      (Dr.eval α = 0 → (c 0).eval α = 0) := by
    intro α β hβ
    obtain ⟨p, D, hφ, hφy, -⟩ := exists_dplace_of R hirr hdegR hT (by rw [Option.some.inj (hT.symm.trans hT₀)]; exact hsq₀)
      (by rw [Option.some.inj (hT.symm.trans hT₀)]; exact hd₀) α β hβ
    have hsx : p.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
    have hc0 : (p.φ R.x).coeff 0 = α := by
      have h1 := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := D.s - HahnSeries.C α) (i := 0)
        (by rw [D.hse]; exact WithTop.coe_lt_coe.2 (by have := D.he; omega))
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_eq_zero] at h1
      rw [hsx, h1]
    have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
      rw [hsx]
      have h1 : D.s = HahnSeries.C α + (D.s - HahnSeries.C α) := by ring
      rw [h1]
      refine le_trans (le_min (orderTop_C α) ?_) HahnSeries.min_orderTop_le_orderTop_add
      rw [D.hse]; exact WithTop.coe_le_coe.2 (by have := D.he; omega)
    have hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (D.e : WithTop ℤ) := by
      rw [hc0, hsx]; exact D.hse
    have hyc : (p.φ R.y).coeff 0 = β := by rw [hφy]; exact D.hYc
    have he0 : (D.e : Ck) ≠ 0 := by have := D.he; exact_mod_cast (show D.e ≠ 0 by omega)
    refine ⟨?_, fun hroot => ?_⟩
    · have h := hres p
      rw [res_gVal_fin_of hT₀ hsq₀ hd₀ hd hlen hT R hdegR p hx D.he hse, hc0, hyc] at h
      have : (D.e : Ck) * ((if D0.eval α = 0 then A0.eval α / D0.derivative.eval α else 0) +
          (if Dr.eval α = 0 then gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
            Dr.derivative.eval α else 0)) = 0 := by
        rw [mul_add]; convert h using 2 <;> split_ifs <;> ring
      exact (mul_eq_zero.1 this).resolve_left he0
    · have h := congrArg p.res hr0
      rw [map_div₀ R.ψ] at h
      rw [DPlace.res_fin_rat_of R hdegR p hT hx D.he hse _ hDrs, hc0, if_pos hroot, ← neg_one_mul,
        show (-1 : L) = algebraMap Ck L (-1) by simp, DPlace.res_const_mul, DPlace.res_deriv, mul_zero] at h
      have hd' : Dr.derivative.eval α ≠ 0 := by
        have := hDrs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact hroot)
        rwa [coe_aeval_eq_eval] at this
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hd') with h1 | h1
      · exact absurd h1 he0
      · exact h1
  have key : ∀ α : Ck, (if D0.eval α = 0 then A0.eval α / D0.derivative.eval α else 0) = 0 ∧
      (Dr.eval α = 0 → ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β = 0) := by
    intro α
    set t := (tCk (Ck := Ck) T).eval α
    set a := if D0.eval α = 0 then A0.eval α / D0.derivative.eval α else 0
    obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq t hn
    have hXne : (X ^ J.C.n - Polynomial.C t : Ck[X]) ≠ 0 := X_pow_sub_C_ne_zero hn t
    by_cases hDr : Dr.eval α = 0
    · have hc0 := (hpt α β₀ hβ₀).2 hDr
      have hrel : ∀ β, β ^ J.C.n = t →
          a + gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β /
            Dr.derivative.eval α = 0 := fun β hβ => by
        have := (hpt α β hβ).1; rwa [if_pos hDr] at this
      have hG0 : gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α 0 = 0 := by
        rw [gAt, Finset.sum_eq_single 0 (fun k _ hk => by rw [zero_pow hk, mul_zero])
          (fun h => absurd (Finset.mem_range.2 hn) h), pow_zero, mul_one]
        exact hc0
      by_cases ht : t = 0
      · have ha : a = 0 := by
          have := hrel 0 (by rw [zero_pow (by omega), ht]); rwa [hG0, zero_div, add_zero] at this
        refine ⟨ha, fun _ β hβ => ?_⟩
        rw [mem_roots hXne, IsRoot, eval_sub, eval_pow, eval_X, eval_C, ht, sub_zero] at hβ
        rw [pow_eq_zero_iff (by omega) |>.1 hβ]; exact hG0
      · -- `n` distinct roots: the polynomial `a + G(α, Y)/D′(α)` vanishes
        set Q : Ck[X] := Polynomial.C a + Polynomial.C (Dr.derivative.eval α)⁻¹ *
          ∑ k ∈ Finset.range J.C.n, Polynomial.C ((c k).eval α) * X ^ k
        have hQeval : ∀ β, Q.eval β = a + gAt (algebraMap ℚ Ck) J.C.n
            (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β / Dr.derivative.eval α := fun β => by
          simp only [Q, eval_add, eval_C, eval_mul, eval_finset_sum, eval_pow, eval_X, gAt, c]
          ring
        have hsep : (X ^ J.C.n - Polynomial.C t : Ck[X]).Separable :=
          separable_X_pow_sub_C t (by exact_mod_cast (show J.C.n ≠ 0 by omega)) ht
        have hQ0 : Q = 0 := by
          refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q (X ^ J.C.n - Polynomial.C t : Ck[X]).roots.toFinset
            (fun β hβ => ?_) ?_
          · rw [Multiset.mem_toFinset, mem_roots hXne, IsRoot, eval_sub, eval_pow, eval_X, eval_C,
              sub_eq_zero] at hβ
            rw [hQeval]; exact hrel β hβ
          · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
              ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]
            refine (natDegree_add_le _ _).trans_lt (max_lt (by simp; omega) ?_)
            refine (natDegree_C_mul_le _ _).trans_lt ?_
            refine (natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_).trans_lt
              (show J.C.n - 1 < J.C.n by omega)
            rw [natDegree_X_pow]; have := Finset.mem_range.1 hk; omega
        have ha : a = 0 := by
          have h1 := congrArg (fun P => P.coeff 0) hQ0
          simp only [Q, coeff_add, coeff_C_zero, coeff_C_mul, finset_sum_coeff,
            Polynomial.coeff_zero] at h1
          rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [coeff_X_pow, if_neg (Ne.symm hk), mul_zero])
            (fun h => absurd (Finset.mem_range.2 hn) h), coeff_X_pow, if_pos rfl, mul_one] at h1
          rw [show (c 0).eval α = 0 from hc0, mul_zero, add_zero] at h1
          exact h1
        refine ⟨ha, fun _ β hβ => ?_⟩
        rw [mem_roots hXne, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hβ
        have h1 := hrel β hβ
        rw [ha, zero_add] at h1
        have hd' : Dr.derivative.eval α ≠ 0 := by
          have := hDrs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact hDr)
          rwa [coe_aeval_eq_eval] at this
        exact (div_eq_zero_iff.1 h1).resolve_right hd'
    · refine ⟨?_, fun h => absurd h hDr⟩
      have := (hpt α β₀ hβ₀).1; rwa [if_neg hDr, add_zero] at this
  refine ⟨fun α hα => ?_, fun α hα β hβ => (key α).2 ((mem_roots hDrs.ne_zero).1 hα) β hβ⟩
  have hroot : D0.eval α = 0 := (mem_roots hD0s.ne_zero).1 hα
  have h1 := (key α).1
  rw [if_pos hroot] at h1
  have hd' : D0.derivative.eval α ≠ 0 := by
    have := hD0s.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact hroot)
    rwa [coe_aeval_eq_eval] at this
  exact (div_eq_zero_iff.1 h1).resolve_right hd'

variable {inp : AlgInput} in
/-- **The residue of `g` at a finite place**, in terms of `A₀/D₀` and `G/D`. -/
lemma res_gVal_fin {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L) (p : DPlace Ck L)
    (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) [DecidableEq Ck] :
    p.res R.gVal =
      (if (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).eval ((p.φ R.x).coeff 0) = 0 then
        (e : Ck) * (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval ((p.φ R.x).coeff 0) /
          (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).derivative.eval ((p.φ R.x).coeff 0) else 0) +
      (if (mC (tp (hermOf J.C (gOf J)).r.d)).eval ((p.φ R.x).coeff 0) = 0 then
        (e : Ck) * gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
          ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0) /
          (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval ((p.φ R.x).coeff 0) else 0) := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T₀, hT₀, hsq₀⟩ := squarefree_of_superM1 hS
  obtain ⟨T₁, hT₁, -, hd₂, -⟩ := infData_facts hS
  rw [hT₀] at hT₁; obtain rfl := Option.some.inj hT₁
  exact res_gVal_fin_of hT₀ hsq₀ (by omega) hd hlen hT R (R.deg hS) p hx he hse

variable {inp : AlgInput} in
/-- **(←) of M1-S13⁰ on `J`:** zero residues at the places through every point give the root
conditions. -/
theorem roots_of_res_zero {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n)
    {T : PQ} (hT : superF J.C = some T) (R : AlgReal J Ck L) (hres : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    (∀ α ∈ (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2)).roots,
      (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1)).eval α = 0) ∧
    (∀ α ∈ (mC (tp (hermOf J.C (gOf J)).r.d)).roots,
      ∀ β ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval α) : Ck[X]).roots),
        gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) α β = 0) := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T₀, hT₀, hsq₀⟩ := squarefree_of_superM1 hS
  obtain ⟨T₁, hT₁, -, hd₂, -⟩ := infData_facts hS
  rw [hT₀] at hT₁; obtain rfl := Option.some.inj hT₁
  exact roots_of_res_zero_of hT₀ hsq₀ (by omega) hd hlen hT R (R.fK_irreducible hS) (R.deg hS) hres

lemma length_red (inp : AlgInput) : (red inp).num.length ≤ (red inp).C.n := by
  simp [red, yreduce]

/-- **M1-S13⁰ (`S₁⁰`'s residue clause is decided).** -/
theorem resZero_iff (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    resZero inp = true ↔ ResidueFree inp := by
  rw [← ResidueFree_red_iff hS]
  obtain ⟨T, hT, -⟩ := infData_facts hS
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  have hT' : superF (red inp).C = some T := hT
  have hlen := length_red inp
  simp only [resZero, Bool.and_eq_true]
  constructor
  · rintro ⟨hQ, hU⟩ Ck L _ _ _ _ _ _ _ R p
    exact res_zero_of_roots hS' hd' hlen hT' R ((resPolyQ_iff hd').1 hQ) ((resPoly_iff hS' hd' hT').1 hU) p
  · intro hres
    obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal hS'
    obtain ⟨hQ, hU⟩ := roots_of_res_zero hS' hd' hlen hT' R (hres _ L R)
    exact ⟨(resPolyQ_iff hd').2 hQ, (resPoly_iff hS' hd' hT').2 hU⟩

end Risch.AlgC.M1
