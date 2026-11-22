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

end Risch.AlgC.M1
