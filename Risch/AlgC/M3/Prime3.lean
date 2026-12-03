import Risch.AlgC.M3.PrimeB3
import Risch.AlgC.M2.Prime

/-!
# ADR 0060 stage S1b: the route (a) prime on K1 (M1-S23ᵃ's and M2-S4's K1 texts)

The K1 texts (ADR 0060 Appendix A part 2, verbatim) of M1-S23ᵃ `exists_goodRed5_a` and M2-S4
`primeOfA_spec`, replaced by the K1 bodies (review H-1). As for `primeOfB_spec3`: M2's
`cofinite_goodA` read `inScope5` only for `|holoIdx| = g`, `g ≥ 1`, `deg f ≥ 1`; `cofinite_goodA_g` is
its proof with those as hypotheses. K0-P3 (`exists_prime_gt_pow_root`) needs no change.

**Cyclic-specific** (ADR 0060 §11): route (a)'s abscissa and Taylor matrix on `yⁿ = T`.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M3

/-- M2's `cofinite_goodA`, for any `g` (its `inScope5` gave only `|holoIdx| = g`, `g ≥ 1`, `deg f ≥ 1`). -/
lemma cofinite_goodA_g (C : Curve) (f : PQ) (hf : superF C = some f) (g : ℕ)
    (hlen : (holoIdx C.n f.natDegree).length = g) (hg1 : 1 ≤ g) (hD : 1 ≤ f.natDegree)
    (x₀ : ℚ) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hdet : (tayMat C.n f x₀ 1 g).det ≠ 0) :
    ∃ N₀, ∀ p, N₀ < p → p.Prime → p % C.n = 1 →
      goodRed5 p C.n f gw = true ∧ pInt p x₀ = true ∧
      ∀ d, 1 ≤ d → d ≤ g →
        leftInvP p (invL C.n f x₀ 1 g d) (taylorM C.n f x₀ 1 d) d = true := by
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
  let Q : List ℚ := [x₀, f.coeff f.natDegree] ++
    (List.range (D + 1)).map f.coeff ++
    (List.range (gw.s.natDegree + 1)).map gw.s.coeff ++
    (List.range (gw.t.natDegree + 1)).map gw.t.coeff ++
    (List.range (g + 1)).flatMap (fun d => (taylorM n f x₀ 1 d).flatten) ++
    (List.range g).flatMap (fun a => (List.range g).map fun i => invEnt n f x₀ 1 g a i)
  refine ⟨ratBound Q + 2, fun p hpN hp hmod => ?_⟩
  have hQ : ∀ q ∈ Q, pInt p q = true := fun q hq => pInt_of_lt p q (by have := le_ratBound hq; omega)
  have hp1 : 1 < p := hp.one_lt
  refine ⟨?_, hQ x₀ (by simp [Q]), ?_⟩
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
      rw [invL_mul n f x₀ 1 g d hdg hlen hdet a b ha hb, sub_self]
      exact pZero_zero p hp1

/-- The facts route (a) reads off `nonWeierA3`. -/
lemma nonWeierA3_facts {n : ℕ} {f : PQ} {x₀ : ℤ} (hx : nonWeierA3 n f x₀ = true) :
    f.eval (x₀ : ℚ) ≠ 0 ∧ nonWeier53 n f x₀ 1 = true := by
  unfold nonWeierA3 at hx
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
  refine ⟨hx.1, ?_⟩
  unfold nonWeier53
  simpa using hx.2

/-- **M3-K1-exists_goodRed5_a (`exists_goodRed5_a`; source: M1-S23ᵃ [new; D3: M1-S23 stays, as its corollary]).** Generated K1 text (ADR 0060 part 2). -/
theorem exists_goodRed5_a3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : Risch.AlgC.M3.nonWeierA3 C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ Risch.AlgC.M3.primeOKA3 C.n f gw x₀ p = true := by
  classical
  obtain ⟨hn2, hg1, hd⟩ := kumSqf_shape h hf
  obtain ⟨ha0, hW⟩ := nonWeierA3_facts hx
  have hlen := holoIdx_length C.n f.natDegree hn2 (by omega)
  have hdet := tayMat_det_of_nonWeier53 C f hf h x₀ 1 hW
  obtain ⟨N₀, hN₀⟩ := cofinite_goodA_g C f hf _ hlen hg1 (by omega) x₀ gw hgw hdet
  obtain ⟨p, hpB, hp, hpn, -, hnum, hden, y, hy⟩ :=
    Risch.NumField.Schur.exists_prime_gt_pow_root C.n (by omega) (f.eval (x₀ : ℚ)) ha0 (max B N₀)
  have hmod : p % C.n = 1 := by rwa [Nat.mod_eq_of_lt (show 1 < C.n by omega)] at hpn
  obtain ⟨hp5, -, hL⟩ := hN₀ p (by omega) hp hmod
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, by omega, ?_⟩
  unfold primeOKA3
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hp5, ?_⟩, (powResMod_iff p C.n _).2 ⟨y, hy⟩⟩, fun d' hd' => ?_⟩
  · unfold pUnit pInt
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h0 => hden (Nat.dvd_of_mod_eq_zero h0), fun h0 => hnum (Int.dvd_of_emod_eq_zero h0)⟩
  · rw [taylorInv3_eq_invL _ _ _ _ hdet, take_invL _ _ _ _ _ _ (by omega)]
    exact hL (d' + 1) (by omega) (by omega)

/-- **M3-K1-primeOfA_spec (`primeOfA_spec`; source: M2-S4 [new; the route [a] prime search answers, and its answer is a route [a] prime]).** Generated K1 text (ADR 0060 part 2). -/
theorem primeOfA_spec3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : Risch.AlgC.M3.nonWeierA3 C.n f x₀ = true) (B : ℕ) :
    (∃ fuel p, Risch.AlgC.M3.primeOfA3 C f gw x₀ B fuel = some p) ∧
    ∀ fuel p, Risch.AlgC.M3.primeOfA3 C f gw x₀ B fuel = some p →
      B < p ∧ goodRed5 p C.n f gw = true ∧ pUnit p (f.eval (x₀ : ℚ)) = true ∧
      (∃ y : ZMod p, y ^ C.n * ((f.eval (x₀ : ℚ)).den : ZMod p) = ((f.eval (x₀ : ℚ)).num : ZMod p)) ∧
      ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f x₀ 1 d) d = true := by
  classical
  refine ⟨?_, fun fuel p hp => ?_⟩
  · obtain ⟨p, hBp, hok⟩ := exists_goodRed5_a3 C h f hf gw hgw x₀ hx B
    refine ⟨p - B, ?_⟩
    unfold primeOfA3
    cases hfind : ((List.range (p - B)).map fun i => B + 1 + i).find? (primeOKA3 C.n f gw x₀) with
    | some q => exact ⟨q, rfl⟩
    | none =>
      exfalso
      have := List.find?_eq_none.1 hfind p
        (List.mem_map.2 ⟨p - B - 1, List.mem_range.2 (by omega), by omega⟩)
      simp [hok] at this
  · unfold primeOfA3 at hp
    have hmem := List.mem_of_find?_eq_some hp
    have hok := List.find?_some hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hmem
    unfold primeOKA3 at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    have : NeZero (B + 1 + i) := ⟨by omega⟩
    refine ⟨by omega, h1, h2, (powResMod_iff _ _ _).1 h3, fun d hd1 hdg =>
      ⟨(taylorInv3 C.n f x₀ 1).take d, ?_⟩⟩
    have := h4 (d - 1) (by omega)
    rwa [Nat.sub_add_cancel hd1] at this

end Risch.AlgC.M2
