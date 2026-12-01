import Risch.AlgC.M2.RB.BoundNF
import Risch.AlgC.M2.Scale
import Risch.AlgC.M2.Bridges
import Risch.AlgC.M2.Prime
import Risch.AlgC.M1.PrimeB
import Risch.NumField.ServiceProofs
import Risch.NumField.Realizes
import Risch.NumField.ServiceNF

/-!
# ADR 0058 part B, B3: the R-B prime (M2-D15, D15b, D15c; M2-S22, M2-S22b)

* M2-D15 `primeOKRB`, M2-D15b `primeOKRBA`, M2-D15c `primeOfRB` (signed texts, verbatim).
* `cofinite_goodB`: G5's good-prime argument at a rational base point `(x₀, y₀)`, cofinitely among
  the primes `≡ 1 (mod n)` (as part A's `cofinite_goodA` at `(x₀, 1)`).
* M2-S22 `exists_primeOKRB`: Schur (the service's `exists_degOnePrimeNF`, K0-P2) past that bound.
* `taylorMK_baseChange_y`: part A's M2-S2b at any rational `y₀`.
* M2-S22b `primeOfRB_spec`: what the search's answer gives at `nfAt P p`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

/-- **M2-D15 (new). An R-B prime for `Kᵢ = NF P`, with a rational base point `(x₀, y₀)`:** M1's
`primeOKB` (D5's conditions) and a degree-1 prime of `NF P` above `p` (`isDegOnePrime`, the service's
test: `P`'s coefficients `p`-integral and a simple root mod `p`). Computed from the input (rule 9c). -/
def primeOKRB (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) (f : PQ) (gw : GoodW)
    (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  primeOKB n f gw x₀ y₀ p && Risch.GC.K.isDegOnePrime P 1 p

/-- **M2-D15b (new).** Without a rational base point (D1): part A's `primeOKA` at `x₀ = x0A` and a
degree-1 prime of `NF P` (then `Yⁿ − a` splits in `ℚ_p`, so the compositum `Kᵢ(α)` has a degree-1
prime above `p`: L-6). -/
def primeOKRBA (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ)
    (p : ℕ) : Bool :=
  primeOKA n f gw x₀ p && Risch.GC.K.isDegOnePrime P 1 p

/-- **M2-D15c (new). The R-B prime search**: the least `p ∈ (B, B + fuel]` passing `ok`. -/
def primeOfRB (ok : ℕ → Bool) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? ok

/-- G5's good-prime argument at a rational base point `(x₀, y₀)`, cofinitely. -/
lemma cofinite_goodB (C : Curve) (f : PQ) (hf : superF C = some f) (hs : inScope5 C = true)
    (xA yA : ℚ) (hy : yA ≠ 0) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5 C.n f xA yA = true) :
    ∃ N₀, ∀ p, N₀ < p → p.Prime → p % C.n = 1 →
      goodRed5 p C.n f gw = true ∧ pInt p xA = true ∧ pUnit p yA = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        leftInvP p (invL C.n f xA yA (supGenus C.n f.natDegree) d) (taylorM C.n f xA yA d) d = true := by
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
  have hdet : (tayMat n f xA yA g).det ≠ 0 := by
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

/-- A service prime for `n` is one for `1`. -/
lemma isDegOnePrime_one {P : CompPoly.Extension.ExtensionParams ℚ} {n p : ℕ}
    (h : Risch.GC.K.isDegOnePrime P n p = true) : Risch.GC.K.isDegOnePrime P 1 p = true := by
  unfold Risch.GC.K.isDegOnePrime at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, -⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨h1, by simp [Nat.mod_one]⟩, h3⟩, h4⟩

/-- **M2-S22 (new; R-B primes exist past every bound).** With a base point: Schur (K0-P2) for `P`'s
modulus and the cofiniteness of D5's conditions (M1-S23ᵇ). -/
theorem exists_primeOKRB (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : basePt C = some (x₀, y₀)) (B : ℕ) :
    ∃ p, B < p ∧ primeOKRB P C.n f gw x₀ y₀ p = true := by
  classical
  obtain ⟨hon, hy0, hW⟩ := basePt_sound C f hf x₀ y₀ hA
  have hsc : inScope5 C = true := by
    have h' := h
    simp only [superM1, Bool.and_eq_true] at h'
    exact h'.1
  have hcop : Nat.gcd C.n f.natDegree = 1 := by
    have h' := hsc
    simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1
  have hn2 := two_le_n_of_superF hf
  have hlen : (holoIdx C.n f.natDegree).length = supGenus C.n f.natDegree :=
    length_holoIdx C.n _ (by omega) hcop
  have hdet : (tayMat C.n f x₀ y₀ (supGenus C.n f.natDegree)).det ≠ 0 := by
    have hW' := hW
    unfold nonWeier5 at hW'
    rw [bne_iff_ne, ne_eq] at hW'
    rwa [tayMat, ← detQ_eq_det _ _ (by simp [taylorM]; exact hlen)
      (fun r hr => by
        simp only [taylorM, List.mem_map] at hr
        obtain ⟨ij, -, rfl⟩ := hr
        exact length_taylorRow _ _ _ _ _ _)]
  have hTI := taylorInv_eq_invL C.n f x₀ y₀ hdet
  obtain ⟨N₀, hN₀⟩ := cofinite_goodB C f hf hsc x₀ y₀ hy0 gw hgw hW
  obtain ⟨p, hpB, hdeg⟩ := Risch.GC.K.exists_degOnePrimeNF P (max B N₀) C.n
  have hpr : p.Prime := (Risch.GC.K.isDegOnePrime_spec P hdeg).1
  have hmod : p % C.n = 1 := by
    have := Risch.GC.K.isDegOnePrime_cong P hdeg
    rw [max_eq_left (by omega), Nat.mod_eq_of_lt (show 1 < C.n by omega)] at this
    exact this
  obtain ⟨hp5, hx, hy, hL⟩ := hN₀ p (by omega) hpr hmod
  refine ⟨p, by omega, ?_⟩
  unfold primeOKRB primeOKB
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨hp5, hx⟩, hy⟩, fun d' hd' => ?_⟩, isDegOnePrime_one hdeg⟩
  rw [hTI, take_invL _ _ _ _ _ _ (by omega)]
  exact hL (d' + 1) (by omega) (by omega)

section OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M2-S2b at any rational `y₀`.** The Taylor matrix over `K` of the base change of `f` at a
rational point `(x₀, y₀)` is the ℚ matrix mapped into `K`. -/
theorem taylorMK_baseChange_y (n : ℕ) (f : PQ) (x₀ y₀ : ℚ) (N : ℕ) :
    Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (Rat.castHom K) f) (x₀ : K) (y₀ : K) N =
      (taylorM n f x₀ y₀ N).map (·.map (Rat.castHom K)) := by
  set φ := Rat.castHom K
  have hx : (x₀ : K) = φ x₀ := rfl
  have hy : (y₀ : K) = φ y₀ := rfl
  unfold Risch.GC.K.taylorMK taylorM
  rw [natDegree_mapRingHom, List.map_map]
  refine List.map_congr_left fun ij _ => ?_
  unfold Risch.GC.K.taylorRowK taylorRow
  simp only [Function.comp_apply]
  rw [hx, hy, eval_mapRingHom', shiftCK_map, ← mapRingHom_pX_pow φ, shiftCK_map, List.map_map]
  have hF : (shiftC f x₀ N).map ((· / φ (f.eval x₀)) ∘ φ) =
      ((shiftC f x₀ N).map (· / f.eval x₀)).map φ := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => by simp [map_div₀]
  have hα : (-(ij.2 : K) / n) = φ (-(ij.2 : ℚ) / n) := by simp [φ]
  have hY : ((powSer (-(ij.2 : ℚ) / n) ((shiftC f x₀ N).map (· / f.eval x₀)) N).map φ).map
      (· * (φ y₀)⁻¹ ^ ij.2) =
      ((powSer (-(ij.2 : ℚ) / n) ((shiftC f x₀ N).map (· / f.eval x₀)) N).map
        (· * y₀⁻¹ ^ ij.2)).map φ := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun a _ => by simp [map_mul, map_inv₀, map_pow]
  rw [hF, hα, powSerK_map, hY, sMulK_map_hom]

end OverK

/-- **M2-S22b (new; `primeRun_spec` over `Kᵢ`, as part A's `primeOfA_spec`; review 2's H-2 and M-3: what the R-B prime gives).**
An answer of the search with `primeOKRB` (base point `(x₀, y₀)`) is past `B`, prime, passes M1's
`primeOKB` (D5) and the degree-1 test, and gives TD-S's hypotheses over `Kᵢ = NF P` at the service's
prime `nfAt P p`: a realizing `σ` (`nfAt_realizes`), `goodRed5K` for the cast data
(`goodRed5K_of_goodRed5`), `pIntK x₀`, `pUnitK y₀`, and `leftInvPK` for the Taylor matrices at
`(x₀, y₀)`. -/
theorem primeOfRB_spec (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : basePt C = some (x₀, y₀)) (B fuel p : ℕ)
    (hp : primeOfRB (primeOKRB P C.n f gw x₀ y₀) B fuel = some p) :
    B < p ∧ p.Prime ∧ primeOKB C.n f gw x₀ y₀ p = true ∧ Risch.GC.K.isDegOnePrime P 1 p = true ∧
    ∀ [hpr : Fact p.Prime],
      letI : Fact (Risch.GC.K.nfAt P p).p.Prime := hpr
      ∃ σ : NF P →+* ℚ_[(Risch.GC.K.nfAt P p).p], (Risch.GC.K.nfAt P p).Realizes σ ∧
        Risch.GC.K.goodRed5K (Risch.GC.K.nfAt P p) C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f)
          ⟨(CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.s), (CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.t)⟩ = true ∧
        Risch.GC.K.pIntK (Risch.GC.K.nfAt P p) (x₀ : NF P) = true ∧
        Risch.GC.K.pUnitK (Risch.GC.K.nfAt P p) (y₀ : NF P) = true ∧
        ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
          ∃ L, Risch.GC.K.leftInvPK (Risch.GC.K.nfAt P p) L
            (Risch.GC.K.taylorMK C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f) (x₀ : NF P) (y₀ : NF P) d) d = true := by
  classical
  unfold primeOfRB at hp
  have hmem := List.mem_of_find?_eq_some hp
  have hok := List.find?_some hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hmem
  unfold primeOKRB at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hB, hdeg⟩ := hok
  have hpr : (B + 1 + i).Prime := (Risch.GC.K.isDegOnePrime_spec P hdeg).1
  refine ⟨by omega, hpr, hB, hdeg, fun {hpr'} => ?_⟩
  obtain ⟨σ, hσ⟩ := Risch.GC.K.nfAt_realizes P 1 (B + 1 + i) hdeg
  set R := Risch.GC.K.nfAt P (B + 1 + i) with hRdef
  have hRp : R.p = B + 1 + i := rfl
  haveI : Fact R.p.Prime := ⟨hpr⟩
  have hB' := hB
  unfold primeOKB at hB'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hB'
  obtain ⟨⟨⟨hp5, hx⟩, hy⟩, hL⟩ := hB'
  refine ⟨σ, hσ, goodRed5K_of_goodRed5 R σ hσ C.n f gw hp5, pIntK_ratCast R hσ x₀ hx,
    pUnitK_ratCast R hσ y₀ hy, fun d hd1 hdg => ?_⟩
  refine ⟨((taylorInv C.n f x₀ y₀).take d).map (·.map (Rat.castHom (NF P))), ?_⟩
  rw [taylorMK_baseChange_y]
  have := hL (d - 1) (by omega)
  rw [Nat.sub_add_cancel hd1] at this
  exact leftInvPK_of_leftInvP R σ hσ _ _ d this

end Risch.AlgC.M2
