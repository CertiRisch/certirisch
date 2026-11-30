import Risch.AlgC.M2.Defs
import Risch.AlgC.M1.PrimeB
import Risch.G5.GoodPrime
import Risch.NumField.Schur

/-!
# ADR 0058 part A, S3: the route (a) prime (A.2)

* `cofinite_goodA`: every prime `p ≡ 1 (mod n)` past a bound computed from the input passes
  `goodRed5`, reads `x₀` integrally and has D5's left inverses at `(x₀, 1)` (G5's
  `exists_good_prime5_inv` argument at `y_A = 1`; no rational point is needed: the base point only
  entered there through `pUnit p y_A`).
* **M1-S23ᵃ `exists_goodRed5_a`**: route (a) primes exist past every bound: K0-P3
  (`exists_prime_gt_pow_root`, for `a = T(x₀)`) past that bound.
* **M2-S4 `primeOfA_spec`**: the search answers, and its answer is a route (a) prime.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1

/-- `powResMod` decides K0-P3's predicate. -/
lemma powResMod_iff (p n : ℕ) [NeZero p] (a : ℚ) :
    powResMod p n a = true ↔ ∃ y : ZMod p, y ^ n * (a.den : ZMod p) = (a.num : ZMod p) := by
  unfold powResMod
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨y, -, hy⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.val, ZMod.val_lt y, by rwa [ZMod.natCast_zmod_val]⟩

/-- G5's cofinite good-prime argument at `(x₀, 1)`. -/
lemma cofinite_goodA (C : Curve) (f : PQ) (hf : superF C = some f) (hs : inScope5 C = true)
    (x₀ : ℚ) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5 C.n f x₀ 1 = true) :
    ∃ N₀, ∀ p, N₀ < p → p.Prime → p % C.n = 1 →
      goodRed5 p C.n f gw = true ∧ pInt p x₀ = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        leftInvP p (invL C.n f x₀ 1 (supGenus C.n f.natDegree) d) (taylorM C.n f x₀ 1 d) d = true := by
  set n := C.n
  set D := f.natDegree
  set g := supGenus n D
  have hn2 : 2 ≤ n := two_le_n_of_superF hf
  have hsc := hs
  unfold inScope5 at hsc
  rw [hf] at hsc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
  obtain ⟨hcop0, hg10⟩ := hsc
  have hcop : Nat.gcd n D = 1 := hcop0
  have hg1 : 1 ≤ g := hg10
  have hlen : (holoIdx n D).length = g := length_holoIdx n D (by omega) hcop
  have hdet : (tayMat n f x₀ 1 g).det ≠ 0 := by
    have hW' := hW
    unfold nonWeier5 at hW'
    rw [bne_iff_ne, ne_eq] at hW'
    rwa [tayMat, ← detQ_eq_det g _ (by simp [taylorM]; exact hlen)
      (fun r hr => by
        simp only [taylorM, List.mem_map] at hr
        obtain ⟨ij, -, rfl⟩ := hr
        exact length_taylorRow _ _ _ _ _ _)]
  have hD : 1 ≤ D := by
    by_contra h
    have h0 : D = 0 := by omega
    have : g = 0 := by
      change supGenus n D = 0
      rw [h0]; simp [supGenus]
    omega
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

/-- The facts route (a) reads off `nonWeierA`. -/
lemma nonWeierA_facts {n : ℕ} {f : PQ} {x₀ : ℤ} (hx : nonWeierA n f x₀ = true) :
    f.eval (x₀ : ℚ) ≠ 0 ∧ nonWeier5 n f x₀ 1 = true := by
  unfold nonWeierA at hx
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
  refine ⟨hx.1, ?_⟩
  unfold nonWeier5
  simpa using hx.2

/-- **M1-S23ᵃ (new; D3: M1-S23 stays, as its corollary).** Route (a) primes exist past every bound
(K0-P3 for `a = T(x₀)`, with the cofiniteness of `goodRed5`'s and D5's other conditions). -/
theorem exists_goodRed5_a (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKA C.n f gw x₀ p = true := by
  classical
  have hsc : inScope5 C = true := by
    have h' := h
    simp only [superM1, Bool.and_eq_true] at h'
    exact h'.1
  have hcop : Nat.gcd C.n f.natDegree = 1 := by
    have h' := hsc
    simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1
  have hn2 := two_le_n_of_superF hf
  obtain ⟨ha0, hW⟩ := nonWeierA_facts hx
  have hlen : (holoIdx C.n f.natDegree).length = supGenus C.n f.natDegree :=
    length_holoIdx C.n _ (by omega) hcop
  have hdet : (tayMat C.n f x₀ 1 (supGenus C.n f.natDegree)).det ≠ 0 := by
    have hW' := hW
    unfold nonWeier5 at hW'
    rw [bne_iff_ne, ne_eq] at hW'
    rwa [tayMat, ← detQ_eq_det _ _ (by simp [taylorM]; exact hlen)
      (fun r hr => by
        simp only [taylorM, List.mem_map] at hr
        obtain ⟨ij, -, rfl⟩ := hr
        exact length_taylorRow _ _ _ _ _ _)]
  obtain ⟨N₀, hN₀⟩ := cofinite_goodA C f hf hsc x₀ gw hgw hW
  obtain ⟨p, hpB, hp, hpn, -, hnum, hden, y, hy⟩ :=
    Risch.NumField.Schur.exists_prime_gt_pow_root C.n (by omega) (f.eval (x₀ : ℚ)) ha0 (max B N₀)
  have hmod : p % C.n = 1 := by rwa [Nat.mod_eq_of_lt (show 1 < C.n by omega)] at hpn
  obtain ⟨hp5, -, hL⟩ := hN₀ p (by omega) hp hmod
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, by omega, ?_⟩
  unfold primeOKA
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hp5, ?_⟩, (powResMod_iff p C.n _).2 ⟨y, hy⟩⟩, fun d' hd' => ?_⟩
  · unfold pUnit pInt
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h0 => hden (Nat.dvd_of_mod_eq_zero h0), fun h0 => hnum (Int.dvd_of_emod_eq_zero h0)⟩
  · rw [taylorInv_eq_invL _ _ _ _ hdet, take_invL _ _ _ _ _ _ (by omega)]
    exact hL (d' + 1) (by omega) (by omega)

/-- **M2-S4 (new; the route (a) prime search answers, and its answer is a route (a) prime).** -/
theorem primeOfA_spec (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    (∃ fuel p, primeOfA C f gw x₀ B fuel = some p) ∧
    ∀ fuel p, primeOfA C f gw x₀ B fuel = some p →
      B < p ∧ goodRed5 p C.n f gw = true ∧ pUnit p (f.eval (x₀ : ℚ)) = true ∧
      (∃ y : ZMod p, y ^ C.n * ((f.eval (x₀ : ℚ)).den : ZMod p) = ((f.eval (x₀ : ℚ)).num : ZMod p)) ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f x₀ 1 d) d = true := by
  classical
  refine ⟨?_, fun fuel p hp => ?_⟩
  · obtain ⟨p, hBp, hok⟩ := exists_goodRed5_a C h f hf gw hgw x₀ hx B
    refine ⟨p - B, ?_⟩
    unfold primeOfA
    cases hfind : ((List.range (p - B)).map fun i => B + 1 + i).find? (primeOKA C.n f gw x₀) with
    | some q => exact ⟨q, rfl⟩
    | none =>
      exfalso
      have := List.find?_eq_none.1 hfind p
        (List.mem_map.2 ⟨p - B - 1, List.mem_range.2 (by omega), by omega⟩)
      simp [hok] at this
  · unfold primeOfA at hp
    have hmem := List.mem_of_find?_eq_some hp
    have hok := List.find?_some hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hmem
    unfold primeOKA at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    have : NeZero (B + 1 + i) := ⟨by omega⟩
    refine ⟨by omega, h1, h2, (powResMod_iff _ _ _).1 h3, fun d hd1 hdg =>
      ⟨(taylorInv C.n f x₀ 1).take d, ?_⟩⟩
    have := h4 (d - 1) (by omega)
    rwa [Nat.sub_add_cancel hd1] at this

end Risch.AlgC.M2
