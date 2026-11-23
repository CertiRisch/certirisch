import Risch.AlgC.M1.PrinOrdAll
import Risch.AlgC.M1.PrinReadInf
import Risch.AlgC.M1.PrinRead

/-!
# ADR 0054 stage M1e: the place at infinity for `prinOf` (M1-S11 completeness)

- `inf_len_one`: a checked support lists exactly one place at infinity (`e = n` there, and
  `Σ e·f = n`).
- `degBnd_iff`: `ord∞(vecL u / δ) ≥ D(∞)` iff every coordinate `uₖ ≠ 0` has
  `deg uₖ ≤ degBnd n m (deg δ) D(∞) k` (L-2 (a): the bounds are exact).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

/-- **Exactly one place is listed at infinity.** -/
theorem inf_len_one (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (s : WSupp)
    (hs : checkSuppP C s = true) : s.inf.places.length = 1 := by
  have hF := checkSuppP_facts hs
  obtain ⟨hpl, hsum, -⟩ := checkFibre_spec hF.fibInf
  obtain ⟨T, -, hn2, -⟩ := infData_facts hS
  have hπ : s.inf.π.natDegree = 1 := by
    rw [hF.piInf, CPolynomial.natDegree_toPoly, pX, CPolynomial.X_toPoly, natDegree_X]
  have hterm : ∀ w ∈ s.inf.places, C.n ≤ w.e * (w.μ.natDegree / s.inf.π.natDegree) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rw [inf_e_eq_n_of C hS s hs i hi, hπ, Nat.div_one]
    have pc := placeCheck_of (hpl _ hw)
    have hirr := irreducible_of_checkIrrQZ _ _ _ pc.μIrr
    have hd : 1 ≤ (s.inf.places[i]).μ.natDegree := by
      rw [CPolynomial.natDegree_toPoly]
      exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
    nlinarith
  have hn : C.atInf.n = C.n := rfl
  rw [hn] at hsum
  have hge : s.inf.places.length * C.n ≤ C.n := by
    calc s.inf.places.length * C.n = (s.inf.places.map fun _ => C.n).sum := by
          simp [List.sum_replicate, List.map_const']
      _ ≤ _ := List.sum_le_sum fun w hw => hterm w hw
      _ = C.n := hsum
  rcases Nat.lt_or_ge s.inf.places.length 1 with h0 | h1
  · have hnil : s.inf.places = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hsum; simp at hsum; omega
  · have : s.inf.places.length ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    omega

/-- **The degree bounds are the order at infinity** (L-2 (a)). -/
theorem degBnd_iff (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (s : WSupp)
    (hs : checkSuppP C s = true) (i : ℕ) (hi : i < s.inf.places.length) (δ : PQ)
    (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ) (hu : ∃ k < C.n, lget u k ≠ 0)
    [Fact (Irreducible (CPolynomial.toPoly (s.inf.places[i]).μ))]
    (ε : FF C.atInf →+* LaurentSeries (Kμ (s.inf.places[i]).μ))
    (hε : IsExpansion C.atInf (s.inf.places[i]) (RingEquiv.refl _) ε) (dinf : ℤ) :
    (dinf : WithTop ℤ) ≤
        (ε (phiInf C (vecL (powB C.n) C u / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly δ)))).orderTop ↔
      ∀ k < C.n, lget u k ≠ 0 → ((lget u k).natDegree : ℤ) ≤
        degBnd C.n ((superF C).getD 0).natDegree δ.natDegree dinf k := by
  obtain ⟨T, hT, hn2, hd2, hgcd, -, -⟩ := infData_facts hS
  have hWe : (s.inf.places[i]).e = C.n := inf_e_eq_n_of C hS s hs i hi
  have hT0 : CPolynomial.toPoly T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hn0 : 0 < C.n := by omega
  have sf := checkSuppP_facts hs
  have pc : PlaceCheck C.atInf (biInf C) pX (s.inf.places[i]) := by
    have := placeCheck_of ((checkFibre_spec sf.fibInf).1 _ (List.getElem_mem hi)); rwa [sf.piInf] at this
  obtain ⟨k₀, hk₀, hk₀0, hmax, hordv⟩ := ord_phi_vec hε pc hT hT0 hgcd hWe hn0 u hu
  have hordb : (ε (phiInf C (vecL (powB C.n) C u / algebraMap (Polynomial ℚ) (FF C)
      (CPolynomial.toPoly δ)))).orderTop =
      ((-((C.n * (lget u k₀).natDegree + T.natDegree * k₀ : ℕ) : ℤ) + C.n * δ.natDegree : ℤ) : WithTop ℤ) := by
    rw [map_div₀, map_div₀, vecL_powB, div_eq_mul_inv, HahnSeries.orderTop_mul, hordv, ← zpow_neg_one,
      orderTop_zpow (ord_phi_poly hε pc _ hδ), ← WithTop.coe_add, hWe, ← CPolynomial.natDegree_toPoly]
    congr 1; ring
  rw [hordb, WithTop.coe_le_coe, hT, Option.getD_some]
  have hdb : ∀ k, (((lget u k).natDegree : ℤ) ≤ degBnd C.n T.natDegree δ.natDegree dinf k ↔
      ((C.n * (lget u k).natDegree + T.natDegree * k : ℕ) : ℤ) ≤ C.n * δ.natDegree - dinf) := by
    intro k
    rw [degBnd, Int.le_ediv_iff_mul_le (by exact_mod_cast hn0)]
    push_cast; constructor <;> intro h <;> linarith
  simp only [hdb]
  constructor
  · intro h k hk hk0
    have := hmax k hk hk0
    have : ((C.n * (lget u k).natDegree + T.natDegree * k : ℕ) : ℤ) ≤
        ((C.n * (lget u k₀).natDegree + T.natDegree * k₀ : ℕ) : ℤ) := by exact_mod_cast this
    linarith
  · intro h
    have := h k₀ hk₀ hk₀0
    linarith

end Risch.AlgC.M1
