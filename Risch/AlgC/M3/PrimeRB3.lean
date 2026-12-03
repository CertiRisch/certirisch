import Risch.AlgC.M3.Prime3
import Risch.AlgC.M2.RB.PrimeRB

/-!
# ADR 0060 stage S1b: the R-B primes with a base point on K1 (M2-S22's and M2-S22b's K1 texts)

The K1 texts (ADR 0060 Appendix A part 2, verbatim) of M2-S22 `exists_primeOKRB` and M2-S22b
`primeOfRB_spec`, replaced by the K1 bodies (review H-1). M2's `cofinite_goodB` read `inScope5` only
for `|holoIdx| = g`, `g ≥ 1`, `deg f ≥ 1`; `cofinite_goodB_g` is its proof with those as hypotheses.
The service (`exists_degOnePrimeNF`, `nfAt_realizes`) and the casts to `Kᵢ` are unchanged.

**Cyclic-specific** (ADR 0060 §11): the torsion test's Taylor matrices on `yⁿ = T`.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M3 Risch.NumField

/-- M2's `cofinite_goodB`, for any `g` (its `inScope5` gave only `|holoIdx| = g`, `g ≥ 1`, `deg f ≥ 1`). -/
lemma cofinite_goodB_g (C : Curve) (f : PQ) (hf : superF C = some f) (g : ℕ)
    (hlen : (holoIdx C.n f.natDegree).length = g) (hg1 : 1 ≤ g) (hD : 1 ≤ f.natDegree)
    (xA yA : ℚ) (hy : yA ≠ 0) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hdet : (tayMat C.n f xA yA g).det ≠ 0) :
    ∃ N₀, ∀ p, N₀ < p → p.Prime → p % C.n = 1 →
      goodRed5 p C.n f gw = true ∧ pInt p xA = true ∧ pUnit p yA = true ∧
      ∀ d, 1 ≤ d → d ≤ g →
        leftInvP p (invL C.n f xA yA g d) (taylorM C.n f xA yA d) d = true := by
  set n := C.n
  set D := f.natDegree
  have hn2 : 2 ≤ n := two_le_n_of_superF hf
  have hlc : f.coeff f.natDegree ≠ 0 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]
    have hf0 : (f : Polynomial ℚ) ≠ 0 := by
      intro h0
      have : D = 0 := by simp [D, CPolynomial.natDegree_toPoly, h0]
      omega
    exact Polynomial.leadingCoeff_ne_zero.2 hf0
  let Q : List ℚ := [xA, yA, f.coeff f.natDegree] ++
    (List.range (D + 1)).map f.coeff ++
    (List.range (gw.s.natDegree + 1)).map gw.s.coeff ++
    (List.range (gw.t.natDegree + 1)).map gw.t.coeff ++
    (List.range (g + 1)).flatMap (fun d => (taylorM n f xA yA d).flatten) ++
    (List.range g).flatMap (fun a => (List.range g).map fun i => invEnt n f xA yA g a i)
  refine ⟨ratBound Q + 2, fun p hpN hp hmod => ?_⟩
  have hQ : ∀ q ∈ Q, pInt p q = true := fun q hq => pInt_of_lt p q (by have := le_ratBound hq; omega)
  have hp1 : 1 < p := hp.one_lt
  have hyQ : yA ∈ Q := by simp [Q]
  have hyb := le_ratBound hyQ
  refine ⟨?_, hQ xA (by simp [Q]), pUnit_of_lt p yA hy (by omega), ?_⟩
  · unfold goodRed5
    have hpoly : ∀ a : PQ, (∀ i ≤ a.natDegree, pInt p (a.coeff i) = true) → polyInt p a = true := by
      intro a ha
      unfold polyInt
      simp only [List.all_eq_true, List.mem_range]
      intro i hi
      exact ha i (by omega)
    have hpf : polyInt p f = true := hpoly f fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))))
    have hps : polyInt p gw.s = true := hpoly gw.s fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩))))
    have hpt : polyInt p gw.t = true := hpoly gw.t fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))
    have hlcu : pUnit p (f.coeff f.natDegree) = true := by
      have hmem : f.coeff f.natDegree ∈ Q := by simp [Q]
      have := le_ratBound hmem
      exact pUnit_of_lt p _ hlc (by omega)
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 % n = 1 := hmod
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [hpf, hps, hpt, hlcu]
    simp [hp, hmod, hp2, hgw]
  · intro d hd1 hdg
    unfold leftInvP
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨by simp [invL], ?_⟩, ?_⟩, ?_⟩
    · intro r hr
      simp only [invL, List.mem_map, List.mem_range] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      refine ⟨by simp [taylorM]; exact hlen.symm, ?_⟩
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hQ _ (by simp only [Q, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]; right; exact ⟨a, by omega, i, hi, rfl⟩)
    · intro r hr x hx
      exact hQ _ (by
        simp only [Q, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_flatten]
        left; right; exact ⟨d, by omega, r, hr, hx⟩)
    · intro a ha b hb
      rw [invL_mul n f xA yA g d hdg hlen hdet a b ha hb, sub_self]
      exact pZero_zero p hp1

/-- **M3-K1-exists_primeOKRB (`exists_primeOKRB`; source: M2-S22 [new; R-B primes exist past every bound]).** Generated K1 text (ADR 0060 part 2). -/
theorem exists_primeOKRB3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : Risch.AlgC.M3.basePt3 C = some (x₀, y₀)) (B : ℕ) :
    ∃ p, B < p ∧ Risch.AlgC.M3.primeOKRB3 P C.n f gw x₀ y₀ p = true := by
  classical
  obtain ⟨hon, hy0, hW⟩ := basePt3_sound C f hf x₀ y₀ hA
  obtain ⟨hn2, hg1, hd⟩ := kumSqf_shape h hf
  have hlen := holoIdx_length C.n f.natDegree hn2 (by omega)
  have hdet := tayMat_det_of_nonWeier53 C f hf h x₀ y₀ hW
  have hTI := taylorInv3_eq_invL C.n f x₀ y₀ hdet
  obtain ⟨N₀, hN₀⟩ := cofinite_goodB_g C f hf _ hlen hg1 (by omega) x₀ y₀ hy0 gw hgw hdet
  obtain ⟨p, hpB, hdeg⟩ := Risch.GC.K.exists_degOnePrimeNF P (max B N₀) C.n
  have hpr : p.Prime := (Risch.GC.K.isDegOnePrime_spec P hdeg).1
  have hmod : p % C.n = 1 := by
    have := Risch.GC.K.isDegOnePrime_cong P hdeg
    rw [max_eq_left (by omega), Nat.mod_eq_of_lt (show 1 < C.n by omega)] at this
    exact this
  obtain ⟨hp5, hx, hy, hL⟩ := hN₀ p (by omega) hpr hmod
  refine ⟨p, by omega, ?_⟩
  unfold primeOKRB3 primeOKB3
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨hp5, hx⟩, hy⟩, fun d' hd' => ?_⟩, isDegOnePrime_one hdeg⟩
  rw [hTI, take_invL _ _ _ _ _ _ (by omega)]
  exact hL (d' + 1) (by omega) (by omega)

/-- **M3-K1-primeOfRB_spec (`primeOfRB_spec`; source: M2-S22b [new; 'primeRun_spec' over 'Kᵢ', as part A's 'primeOfA_spec'; review 2's H-2 and M-3: what the R-B prime gives]).** Generated K1 text (ADR 0060 part 2). -/
theorem primeOfRB_spec3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : Risch.AlgC.M3.basePt3 C = some (x₀, y₀)) (B fuel p : ℕ)
    (hp : primeOfRB (Risch.AlgC.M3.primeOKRB3 P C.n f gw x₀ y₀) B fuel = some p) :
    B < p ∧ p.Prime ∧ Risch.AlgC.M3.primeOKB3 C.n f gw x₀ y₀ p = true ∧ Risch.GC.K.isDegOnePrime P 1 p = true ∧
    ∀ [hpr : Fact p.Prime],
      letI : Fact (Risch.GC.K.nfAt P p).p.Prime := hpr
      ∃ σ : NF P →+* ℚ_[(Risch.GC.K.nfAt P p).p], (Risch.GC.K.nfAt P p).Realizes σ ∧
        Risch.GC.K.goodRed5K (Risch.GC.K.nfAt P p) C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f)
          ⟨(CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.s), (CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.t)⟩ = true ∧
        Risch.GC.K.pIntK (Risch.GC.K.nfAt P p) (x₀ : NF P) = true ∧
        Risch.GC.K.pUnitK (Risch.GC.K.nfAt P p) (y₀ : NF P) = true ∧
        ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
          ∃ L, Risch.GC.K.leftInvPK (Risch.GC.K.nfAt P p) L
            (Risch.GC.K.taylorMK C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f) (x₀ : NF P) (y₀ : NF P) d) d = true := by
  classical
  unfold primeOfRB at hp
  have hmem := List.mem_of_find?_eq_some hp
  have hok := List.find?_some hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hmem
  unfold primeOKRB3 at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hB, hdeg⟩ := hok
  have hpr : (B + 1 + i).Prime := (Risch.GC.K.isDegOnePrime_spec P hdeg).1
  refine ⟨by omega, hpr, hB, hdeg, fun {hpr'} => ?_⟩
  obtain ⟨σ, hσ⟩ := Risch.GC.K.nfAt_realizes P 1 (B + 1 + i) hdeg
  set R := Risch.GC.K.nfAt P (B + 1 + i) with hRdef
  have hRp : R.p = B + 1 + i := rfl
  haveI : Fact R.p.Prime := ⟨hpr⟩
  have hB' := hB
  unfold primeOKB3 at hB'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hB'
  obtain ⟨⟨⟨hp5, hx⟩, hy⟩, hL⟩ := hB'
  refine ⟨σ, hσ, goodRed5K_of_goodRed5 R σ hσ C.n f gw hp5, pIntK_ratCast R hσ x₀ hx,
    pUnitK_ratCast R hσ y₀ hy, fun d hd1 hdg => ?_⟩
  refine ⟨((taylorInv3 C.n f x₀ y₀).take d).map (·.map (Rat.castHom (NF P))), ?_⟩
  rw [taylorMK_baseChange_y]
  have := hL (d - 1) (by omega)
  rw [Nat.sub_add_cancel hd1] at this
  exact leftInvPK_of_leftInvP R σ hσ _ _ d this

end Risch.AlgC.M2
