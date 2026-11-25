import Risch.G5.K.BasePt

/-!
# K0-3: ADR 0038 P4 part 3 (step 2) over `K`: `ψ = (x − x_A)^{Nd}·φ` lies in `R`

If `div φ = N·(E − d·A)` with `E ≥ 0`, then `ψ = (x − x_A)^{Nd}·φ` has no pole at any finite place:
at `A`, `ord ψ = Nd + N(E_A − d) = N·E_A ≥ 0`; elsewhere `ord ψ ≥ N·E ≥ 0` (`psi_regular_ofK`). By
P3a, `ψ ∈ R = K[x, y]/(yⁿ − f)` (`psi_inR_ofK`). Over `K` (port5.py): the readings `baseOKK`,
`goodRed5K` are at any `R : DegOnePrime K` (for `main`'s `c.p`); only their shape and the Bézout
identity are used, so no embedding appears. `main`'s `psi_regular`, `psi_inR` (the `checkSupp` forms)
are not reached by scope (a) and are not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} (D : DegOnePrimeSystem K)

open Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable (inp : (TorInput5K K W)) [Fact (Irreducible inp.C.toPolyK)]

/-- **Step 2: `ψ` is regular at every finite place.** -/
theorem psi_regular_ofK (c : (KCert5K K W))
    (hsupp : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (R : DegOnePrime K) (hA : baseOKK R (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.A = true)
    (hE : Risch.GC.K.checkMults (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E = true)
    (hE0 : ∀ l ∈ c.E.fin, ∀ x ∈ l, 0 ≤ x) (hEi : ∀ x ∈ c.E.inf, 0 ≤ x)
    (hd : 1 ≤ degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)
    (N : ℕ) (Y : Risch.GC.K.Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (Risch.GC.K.repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : Risch.GC.K.PrincipalRel inp.C Y 0 φ) (v : HeightOneSpectrum (Risch.GC.K.OC inp.C)) :
    Risch.GC.K.Place.val inp.C (.inl v)
      ((xF inp.C - algebraMap (RatFunc K) (FF inp.C) (RatFunc.C (ratPtK (baseWK inp c)).1)) ^
        (N * (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E).toNat) * φ) ≤ 1 := by
  classical
  set s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext
  set d := degEK s' c.E with hddef
  set w := baseWK inp c with hwdef
  simp only [baseOKK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
  obtain ⟨⟨hA1, hA2⟩, ⟨⟨hμ1, he1⟩, -⟩, -⟩ := hA
  have hfA : s'.fins.getD c.A.1 default = s'.fins[c.A.1] := List.getD_eq_getElem _ _ hA1
  rw [hfA] at hA2 hμ1 he1
  have hpA : s'.fins[c.A.1].places.getD c.A.2 default = s'.fins[c.A.1].places[c.A.2] :=
    List.getD_eq_getElem _ _ hA2
  rw [hpA] at hμ1 he1
  have hw' : w = s'.fins[c.A.1].places[c.A.2] := by
    rw [hwdef, baseWK]; exact (congrArg (fun fw : (FibreWK K W) => fw.places.getD c.A.2 default) hfA).trans hpA
  have hB_basis := hsupp.fin
  have hB_span := hsupp.span
  have hfib := hsupp.fibs
  have hmax := hB_basis
  obtain ⟨vA, -, -, -, huniq, -, -⟩ := Risch.GC.K.fibre_place inp.B inp.mc hmax s'.fins[c.A.1]
    (hfib _ (List.getElem_mem hA1)) ⟨c.A.2, hA2⟩
  have hvA : Risch.GC.K.PlaceIs inp.C s'.fins[c.A.1].places[c.A.2] vA.asIdeal := (huniq vA).2 rfl
  -- the orders of `φ`
  have hφv : Risch.GC.K.Place.val inp.C (.inl v) φ =
      WithZero.exp (-((N : ℤ) * (Risch.GC.K.wdivFun inp.C s' c.E (.inl v) -
        d * Finsupp.single (.inl vA : Risch.GC.K.Place inp.C) 1 (.inl v)))) := by
    have := hφ.2 (.inl v)
    rw [this, Finsupp.coe_zero, Pi.zero_apply, zero_sub, hY]
    simp only []
    rw [wdivFun_xMults_ofK inp.C hsupp hE c.A hA1 hA2 d vA hvA]
  have hEv : 0 ≤ Risch.GC.K.wdivFun inp.C s' c.E (.inl v) := Risch.GC.K.wdivFun_nonneg inp.C hE0 hEi _
  have hdn : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg (by omega)
  -- `x − x_A ∈ Risch.GC.K.OC`
  set t : FF inp.C := xF inp.C - algebraMap (RatFunc K) (FF inp.C) (RatFunc.C (ratPtK w).1)
  have ht1 : Risch.GC.K.Place.val inp.C (.inl v) t ≤ 1 := by
    have : t = algebraMap (Risch.GC.K.OC inp.C) (FF inp.C)
        (algebraMap K[X] (Risch.GC.K.OC inp.C) (X - Polynomial.C (ratPtK w).1)) := by
      rw [← IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC inp.C) (FF inp.C),
        IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF inp.C), map_sub, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, map_sub]
      rfl
    rw [this]
    exact HeightOneSpectrum.valuation_le_one v _
  change v.valuation (FF inp.C) (t ^ (N * d.toNat) * φ) ≤ 1
  change v.valuation (FF inp.C) φ = _ at hφv
  change v.valuation (FF inp.C) t ≤ 1 at ht1
  rw [map_mul, map_pow, hφv]
  by_cases hv : v = vA
  · have hvb := val_base_ofK hsupp (List.getElem_mem hA1) (List.getElem_mem hA2) vA hvA hμ1 he1
    have ht' : t = xF inp.C - algebraMap (RatFunc K) (FF inp.C)
        (RatFunc.C (ratPtK s'.fins[c.A.1].places[c.A.2]).1) := by rw [← hw']
    have htA : v.valuation (FF inp.C) t = WithZero.exp (-1) := by rw [hv, ht']; exact hvb
    rw [htA, Finsupp.single_apply, if_pos (by rw [hv]), ← WithZero.exp_nsmul, ← WithZero.exp_add,
      WithZero.exp_le_one_iff]
    rw [nsmul_eq_mul]
    push_cast
    rw [hdn]
    nlinarith
  · rw [Finsupp.single_apply, if_neg (fun h => hv (Sum.inl_injective h).symm), mul_zero, sub_zero]
    calc v.valuation (FF inp.C) t ^ (N * d.toNat) * WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun inp.C s' c.E (.inl v)))
        ≤ 1 * 1 := by
          refine mul_le_mul' (pow_le_one' ht1 _) ?_
          rw [WithZero.exp_le_one_iff]
          have := mul_nonneg (Nat.cast_nonneg N) hEv
          linarith
      _ = 1 := one_mul 1

/-- The Bézout identity of an eligible prime, as an equation. -/
lemma bezout_of_goodRed5K {R : DegOnePrime K} {n : ℕ} {f : (Poly K)} {gw : (GoodWK K)}
    (hp : goodRed5K R n f gw = true) :
    gw.s * f + gw.t * CPolynomial.derivative f = 1 := by
  simp only [goodRed5K, Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.2

/-- **Step 2: `ψ ∈ R`.** -/
theorem psi_inR_ofK (c : (KCert5K K W)) (f : (Poly K)) (hf : Risch.GC.K.superF inp.C = some f)
    (hsupp : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (R : DegOnePrime K) (hp : goodRed5K R inp.C.n f c.gw = true)
    (hA : baseOKK R (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.A = true)
    (hE : Risch.GC.K.checkMults (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E = true)
    (hE0 : ∀ l ∈ c.E.fin, ∀ x ∈ l, 0 ≤ x) (hEi : ∀ x ∈ c.E.inf, 0 ≤ x)
    (hd : 1 ≤ degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)
    (N : ℕ) (Y : Risch.GC.K.Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (Risch.GC.K.repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : Risch.GC.K.PrincipalRel inp.C Y 0 φ) :
    ∃ b : Fin inp.C.n → Polynomial K, InRK inp.C
      ((xF inp.C - algebraMap (RatFunc K) (FF inp.C) (RatFunc.C (ratPtK (baseWK inp c)).1)) ^
        (N * (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E).toNat) * φ) b :=
  inR_of_regularK inp.C f hf c.gw (bezout_of_goodRed5K hp) _
    (psi_regular_ofK inp c hsupp R hA hE hE0 hEi hd N Y φ hY hφ)

end Risch.G5.K
