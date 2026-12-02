import Risch.AlgC.M2.RB.PrimeRBA

/-!
# ADR 0058 part B, §11j: the R-B prime by direct checks

* M2-S23a `checkNF_of_boundNF`: past `boundNF`, a service prime passes `checkNF` (existence only).
* M2-D15d `primeOKRBS`, M2-D15e `primeOKRBAS`: M2-D15/D15b's tests and `checkNF` at `nfAt P p`.
* M2-S22c, M2-S22d: their primes exist past every bound (M2-S22/S22a at `max B (boundNF …)`, then
  M2-S23a): `boundNF` appears only here.
* M2-S22e `primeOfRBS_spec`: M2-S22b for the checked search, with `checkNF` added.
-/

set_option linter.unusedVariables false

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GC.K Risch.NumField Risch.AlgC.M1

/-- **M2-S23a (new, §11j; existence only). Past `boundNF`, a service prime passes the check.** -/
theorem checkNF_of_boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (s : Risch.GC.K.WSuppK (NF P) W) (f : Poly (NF P)) (p : ℕ)
    (hdeg : Risch.GC.K.isDegOnePrime P 1 p = true) (hp : boundNF P s f < p) :
    checkNF (Risch.GC.K.nfAt P p) s f = true := by
  have hpr : Fact p.Prime := ⟨(Risch.GC.K.isDegOnePrime_spec P hdeg).1⟩
  have : Fact (Risch.GC.K.nfAt P p).p.Prime := hpr
  obtain ⟨σ, hσ⟩ := Risch.GC.K.nfAt_realizes P 1 p hdeg
  exact List.all_eq_true.2 (polyIntK_of_boundNF P s f (Risch.GC.K.nfAt P p) σ hσ hp)

/-- **M2-D15d (new, §11j).** With a rational base point: M2-D15's test and the direct check at the
service's prime `nfAt P p`. -/
def primeOKRBS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : WSuppK (NF P) W) (fK : Poly (NF P)) (n : ℕ) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  primeOKRB P n f gw x₀ y₀ p && checkNF (nfAt P p) s fK

/-- **M2-D15e (new, §11j).** Without a rational base point: M2-D15b's test and the direct check. -/
def primeOKRBAS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : WSuppK (NF P) W) (fK : Poly (NF P)) (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  primeOKRBA P n f gw x₀ p && checkNF (nfAt P p) s fK

/-- **M2-S22c (new, §11j). R-B primes with the check exist past every bound** (base point): M2-S22 at
`max B (boundNF P s fK)` and M2-S23a. -/
theorem exists_primeOKRBS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P))
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : basePt C = some (x₀, y₀)) (B : ℕ) :
    ∃ p, B < p ∧ primeOKRBS P s fK C.n f gw x₀ y₀ p = true := by
  obtain ⟨p, hBp, hp⟩ := exists_primeOKRB P C h f hf gw hgw x₀ y₀ hA (max B (boundNF P s fK))
  have hdeg : isDegOnePrime P 1 p = true := by
    unfold primeOKRB at hp; simp only [Bool.and_eq_true] at hp; exact hp.2
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hBp, ?_⟩
  unfold primeOKRBS
  rw [hp, Bool.true_and]
  exact checkNF_of_boundNF P s fK p hdeg (lt_of_le_of_lt (le_max_right _ _) hBp)

/-- **M2-S22d (new, §11j; D1, B5).** Without a base point: M2-S22a at `max B (boundNF P s fK)` and
M2-S23a. -/
theorem exists_primeOKRBAS (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P))
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKRBAS P s fK C.n f gw x₀ p = true := by
  obtain ⟨p, hBp, hp⟩ := exists_primeOKRBA P C h f hf gw hgw x₀ hx (max B (boundNF P s fK))
  have hdeg : isDegOnePrime P 1 p = true := by
    unfold primeOKRBA at hp; simp only [Bool.and_eq_true] at hp; exact hp.2
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hBp, ?_⟩
  unfold primeOKRBAS
  rw [hp, Bool.true_and]
  exact checkNF_of_boundNF P s fK p hdeg (lt_of_le_of_lt (le_max_right _ _) hBp)

/-- The search on the one-candidate window `(p − 1, p]`. -/
lemma primeOfRB_single (ok : ℕ → Bool) (p : ℕ) (hp1 : 1 ≤ p) (hok : ok p = true) :
    primeOfRB ok (p - 1) 1 = some p := by
  unfold primeOfRB
  simp [Nat.sub_add_cancel hp1, hok]

/-- **M2-S22e (new, §11j; M2-S22b for the checked search).** An answer of the search with
`primeOKRBS` gives M2-S22b's conclusions and the check at `nfAt P p`. -/
theorem primeOfRBS_spec (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (s : WSuppK (NF P) W) (fK : Poly (NF P))
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : Risch.G5.superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : basePt C = some (x₀, y₀)) (B fuel p : ℕ)
    (hp : primeOfRB (primeOKRBS P s fK C.n f gw x₀ y₀) B fuel = some p) :
    B < p ∧ p.Prime ∧ primeOKB C.n f gw x₀ y₀ p = true ∧ Risch.GC.K.isDegOnePrime P 1 p = true ∧
    checkNF (nfAt P p) s fK = true ∧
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
  have hmem := List.mem_of_find?_eq_some hp
  have hok := List.find?_some hp
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hmem
  have hBp : B < p := by omega
  unfold primeOKRBS at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hbase, hck⟩ := hok
  obtain ⟨-, hpr, hB, hdeg, hrest⟩ := primeOfRB_spec P C h f hf gw hgw x₀ y₀ hA (p - 1) 1 p
    (primeOfRB_single _ p (by omega) hbase)
  exact ⟨hBp, hpr, hB, hdeg, hck, hrest⟩

end Risch.AlgC.M2
