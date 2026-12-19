import Risch.GC.C6c4.Cofin
import Risch.GC.C6c4.Tube
import Risch.GC.C6c4.LeftInv

/-!
# ADR 0065 C6c-4 S5 `redGate_cofinite`, S6 `primeTestC_cofinite`, D6 `primeSearchC`, S7 `primeSearchC_spec`

Texts verbatim from the signed C6c-4 draft v1 (`e75550d4…`), as copied into the C6c-4b draft (`2e7882e2664a5e94…`).
-/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Srch

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField

/-! ## S5 C6c-3's S12 (moved here, §28.23; text unchanged) -/

section Gate

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **C6c-4-S5 `redGate_cofinite`** (C6c-3's S12, moved to C6c-4 by the lead, §28.23; the text is the signed
draft's). At all but finitely many service primes the gate passes, on a support with `SuppFacts`, any shaped `m` of
degree 0, and an honest `mc`. The finitely many failures: `p = 2`; `p ∣ n`; bad reduction (`goodAt_cofinite`'s
list); a non-integral support witness (finitely many denominators); `μ̄` not squarefree or two places' `μ̄`
sharing a factor (the reduced support collides: discriminants and pairwise resultants of the `μ`, `π`, nonzero
over `K`, are units); a reduced separator failing (`checkFibreK`'s rows: finitely many nonzero elements of `K`
that must be units); `mc0.one` longer than `n` (never, given `hone`); and `deg D̄ ≠ 0` (excluded with the
collisions: `degWK` reads the multiplicities and the degrees of the `μ`, and once `π̄`, `μ̄` are squarefree and
coprime as above, each `K`-place's `μ̄` splits into the reduced places' `μk`, each assigned to one `πj`, whose degrees
add up). -/
theorem redGate_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       redGateC (Dsys.find b k) C B mc Bi mci δ s m) = true := by
  obtain ⟨b₀, hb₀⟩ := Risch.GC.C6c.Gate.gateAt_cofinite Dsys k S C hA s hs
  refine ⟨b₀, fun b hb => ?_⟩
  let _ : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  obtain ⟨σ, hR⟩ := Dsys.realizes b k
  exact Risch.GC.C6c.Gate.redGate_of_at (Dsys.find b k) hR S C hA s hs m hm hdeg hone (hb₀ b hb)

end Gate

/-! ## S6–S7 totality and the search -/

section Total

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {K' : Type} [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

/-- **C6c-4-S6 `primeTestC_cofinite`** (R-C6c-1 extended, the termination fact). Given a checked base point over
`K′`, the predicate holds at all but finitely many service primes of `K′`: `goodAt_cofinite` (mapped certificate,
`checkAccept_map`), S5 at `comapSys ι D′`, `R′`-integrality and unit-ness of finitely many nonzero elements of `K′`
(`x_A`, the `aᵢ`, `D(x_A)`, `det taylorCKc`, the entries of `taylorCKc`), then S2, S3, S4. -/
theorem primeTestC_cofinite (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    ∃ b₀, ∀ b, b₀ ≤ b → primeTestC D' k ι C B mc Bi mci δ s m xA yA a b = true := by
  have hA' : AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ = true := by
    rw [Risch.GC.AC.checkAccept_map]; exact hA
  have hb' := hbase
  simp only [baseCheckC, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb'
  obtain ⟨⟨⟨hPA, -⟩, hg⟩, hdet⟩ := hb'
  have hD := (Risch.GC.C6a.genericA_spec hg).2.1
  rw [← CPolynomial.eval_toPoly] at hD
  have hδ := Risch.GC.C5c.OverK.delta_length_of_accept hA
  set M := taylorCKc (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) xA yA δ (genusC δ) with hM
  have hlen : M.length = genusC δ := by
    rw [hM, taylorCKc, List.length_map]; exact Risch.GC.C5c.length_holoIdxC _ _ hδ
  have hrow : ∀ r ∈ M, r.length = genusC δ := fun r hr => by
    rw [hM, taylorCKc] at hr
    obtain ⟨ia, -, rfl⟩ := List.mem_map.1 hr
    simp
  obtain ⟨b1, hb1⟩ := Risch.GC.C6.goodAt_cofinite D' k hA'
  obtain ⟨b2, hb2⟩ := redGate_cofinite (comapSys ι D') k S C hA s hs m hm hdeg hone
  obtain ⟨b3, hb3⟩ := Risch.G5.K.cofinite_listK D' k
    (xA :: a ++ [(discBK C.n (CM.mapMC ι mc)).eval xA, Risch.GC.K.detK M] ++ M.flatten)
  refine ⟨max b1 (max b2 b3), fun b hb => ?_⟩
  let _ : Fact (D'.find b k).p.Prime := ⟨D'.prime b k⟩
  obtain ⟨σ, hR⟩ := D'.realizes b k
  have hg1 := hb1 b (by omega)
  simp only [Risch.GC.C6.goodAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hg1
  have hint : ∀ x ∈ xA :: a ++ [(discBK C.n (CM.mapMC ι mc)).eval xA, Risch.GC.K.detK M] ++ M.flatten,
      pIntK (D'.find b k) x = true := fun x hx => by
    by_cases h0 : x = 0
    · rw [h0]; exact (hR.isInt_iff 0).2 (by simp)
    · exact (hb3 b (by omega) x hx h0).1
  have hx : pIntK (D'.find b k) xA = true := hint xA (by simp)
  have ha : ∀ i, pIntK (D'.find b k) (a.getD i 0) = true := fun i => by
    by_cases hi : i < a.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hint _ (by simp [List.getElem_mem hi])
    · rw [List.getD_eq_default _ _ (by omega)]; exact (hR.isInt_iff 0).2 (by simp)
  have hDr : (D'.find b k).res ((discBK C.n (CM.mapMC ι mc)).eval xA) ≠ 0 :=
    (hb3 b (by omega) _ (by simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inr (Or.inl rfl))) hD).2
  have hdr : (D'.find b k).res (Risch.GC.K.detK M) ≠ 0 := (hb3 b (by omega) _ (by simp) hdet).2
  have hε := epsC_tube (D'.find b k) hR (CM.mapC ι C) hA' hg1.2 xA a hPA hx ha hDr
  have hsep := sepC_of_tube (D'.find b k) hR (CM.mapC ι C) hA' hg1.2 xA a hPA hx ha _ hε
  have hLg := leftInvC_spec (D'.find b k) hR (genusC δ) M hlen hrow
    (fun r hr x hx => hint x (by simp only [List.mem_append]; exact Or.inr (List.mem_flatten.2 ⟨r, hr, hx⟩))) hdr
  have hgate := hb2 b (by omega)
  unfold primeTestC primeTestAt witTestAt
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨⟨hg1.1, hg1.2⟩, hgate⟩, ⟨⟨⟨⟨hx, fun x hx' => hint x (by simp [hx'])⟩, hε⟩, hsep⟩, hLg⟩⟩

/-- Existence (proved from S6). -/
theorem exists_primeTestC (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    ∃ b, primeTestC D' k ι C B mc Bi mci δ s m xA yA a b = true := by
  obtain ⟨b₀, h⟩ := primeTestC_cofinite D' k ι S C hA s hs m hm hdeg hone xA yA a hbase
  exact ⟨b₀, h b₀ le_rfl⟩

/-- **C6c-4-D6 `primeSearchC`. The prime search** (D-C6c-2: `Nat.find` on S6, no fuel): the least service index
whose prime passes `primeTestC`. -/
def primeSearchC (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) : ℕ :=
  Nat.find (exists_primeTestC D' k ι S C hA s hs m hm hdeg hone xA yA a hbase)

/-- **C6c-4-S7 `primeSearchC_spec`** (proved): the found index passes, and no smaller one does. -/
theorem primeSearchC_spec (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    primeTestC D' k ι C B mc Bi mci δ s m xA yA a
        (primeSearchC D' k ι S C hA s hs m hm hdeg hone xA yA a hbase) = true ∧
      ∀ b < primeSearchC D' k ι S C hA s hs m hm hdeg hone xA yA a hbase,
        primeTestC D' k ι C B mc Bi mci δ s m xA yA a b = false := by
  refine ⟨Nat.find_spec (exists_primeTestC D' k ι S C hA s hs m hm hdeg hone xA yA a hbase), fun b hb => ?_⟩
  have := Nat.find_min (exists_primeTestC D' k ι S C hA s hs m hm hdeg hone xA yA a hbase) hb
  simpa using this

end Total

end Risch.GC.C6c.Srch
