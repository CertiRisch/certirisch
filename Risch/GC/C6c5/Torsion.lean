import Risch.GC.C6c5.Defs
import Risch.GC.C6c5.BridgeS8
import Risch.GC.C6.C5c5.PlaceA

/-!
# ADR 0065 C6c-5 (part 2): S11 `principal_dvd` and S9 `torsion_step` (signed texts, draft v2)

Statements and docstrings verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`). S9 is proved
as the draft says: S4 `ordAtC_spec` gives the prime and the order test, C6c-4's `primeTestAt_sound` the witness rows,
S6 `hred_ext'` the reduced principality, `torsion_iff_red_C_ext` its `⇐`, S11 the multiple.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar genusC)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

section Bridge

/-- **C6c-5-S11 `principal_dvd`.** `N₀·D` principal and `N₀ ∣ N` give `N·D` principal (the lcm over coordinates). -/
theorem principal_dvd {F : Type} [Field F] [DecidableEq F] [PerfectField F] (C : Curve F)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)] (D : Risch.GC.K.Divisor C)
    {N₀ N : ℕ} (hdvd : N₀ ∣ N) (h : ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N₀ • D) 0 φ) :
    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ ^ k, pow_ne_zero _ hφ.1, fun p => ?_⟩
  have hpow : ∀ j : ℕ, Risch.GC.K.Place.val C p (φ ^ j) = Risch.GC.K.Place.val C p φ ^ j := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, Risch.GC.K.Place.val_one]
    | succ j ih => rw [pow_succ, Risch.GC.K.Place.val_mul, ih, pow_succ]
  rw [hpow, hφ.2 p, ← WithZero.exp_nsmul]
  congr 1
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_sub, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul]
  ring

end Bridge

section Run

/-- **C6c-5-S9 `torsion_step` (the core, generic over `K ⊆ K′`).** If `D` (`⇑D = wdivFun s m`, degree `0` side
facts as in the run) has a principal positive multiple, and `ordAtC` answers `N₀` with `N₀ ∣ N`, then `N·D` is
principal: S4 gives the prime and the test, S6 `hred`, `torsion_iff_red_C_ext` its `⇐`, S11 the multiple. -/
theorem torsion_step {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    {W : Type} [Inhabited W] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']
    (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (htor : ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ)
    (N₀ N : ℕ) (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N₀) (hdvd : N₀ ∣ N) :
    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  obtain ⟨hN₀, hm, hdeg, b, hpt, hT⟩ := ordAtC_spec D' ι S C hA s hs xA yA a hbase m N₀ h
  have : Fact (D'.find b 1).p.Prime := ⟨D'.prime b 1⟩
  obtain ⟨σ, hR⟩ := D'.realizes b 1
  obtain ⟨hp2, hgood, hgate, -, hPA, hxA, ha, hDi, hε, hsep, hLg⟩ :=
    primeTestAt_sound ι (D'.find b 1) σ hR C hA s m xA yA a hbase hpt
  have hA' : AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ = true := by
    rw [AC.checkAccept_map]; exact hA
  -- the reduced curve's instances at `R′` (good reduction of the mapped curve, `p ∤ n` from the gate)
  obtain ⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0, hred⟩ : ∃ (C0 : Curve (ZMod (D'.find b 1).p))
      (B0 : OrderBasis (ZMod (D'.find b 1).p)) (mc0 : MaxCert (ZMod (D'.find b 1).p))
      (Bi0 : OrderBasis (ZMod (D'.find b 1).p)) (mci0 : MaxCert (ZMod (D'.find b 1).p))
      (Bs0 : OrderBasis (ZMod (D'.find b 1).p)) (mcs0 : MaxCert (ZMod (D'.find b 1).p)),
      redAll (comapF ι (D'.find b 1)) C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) := by
    obtain ⟨⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0⟩, h⟩ :=
      Option.isSome_iff_exists.1 (Risch.GC.C6c.Ord.redAll_isSome_of_gate (comapF ι (D'.find b 1)) hgate)
    exact ⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0, h⟩
  obtain ⟨hpn, -, -⟩ := Risch.GC.C6c.Ord.gate_parts (comapF ι (D'.find b 1)) hgate hred
  obtain ⟨hC0, -⟩ := Risch.GC.C6c.Ord.redAll_eq_some (comapF ι (D'.find b 1)) hred
  have hC0' : Risch.GC.C6.redCK (D'.find b 1) (CM.mapC ι C) = some C0 := by
    rw [← Risch.GC.C6c5.redCK_comapF]; exact hC0
  obtain ⟨-, -, hirrb, hsepb⟩ := Risch.GC.C6c.Ord.redInst (D'.find b 1) (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc)
    (CM.mapB ι Bi) (CM.mapMC ι mci) δ C0 hC0' hgood hpn
  have : Fact (Irreducible (redCurveK (D'.find b 1) (CM.mapC ι C)).toPolyK) := ⟨hirrb⟩
  have := hsepb
  -- S6 at `N₀`
  have hred' := hred_ext' hK ι S C hA s hs m hm (D'.find b 1) σ hR hgate D hD N₀ hT
  -- the place at `A` and the integral `θ`
  obtain ⟨vA, hvA⟩ := Risch.GC.C5c.OverK.exists_placeAK (CM.mapC ι C) hA' xA a hPA
  let θ := thetaC (D'.find b 1) C.n (epsC (D'.find b 1) C.n (CM.mapMC ι mc) xA a)
  let θO : Risch.GC.K.OC (CM.mapC ι C) := ∑ i : Fin (CM.mapC ι C).n,
    algebraMap (Polynomial K') (Risch.GC.K.OC (CM.mapC ι C)) (CPolynomial.toPoly (lget θ i)) *
      ⟨(CM.mapB ι B).elemR (CM.mapC ι C) i, Risch.GC.C5b.OverK.elemR_mem_OC hA' i⟩
  have hθO : (θO : FF (CM.mapC ι C)) = ∑ i : Fin (CM.mapC ι C).n,
      algebraMap (Polynomial K') (FF (CM.mapC ι C)) (CPolynomial.toPoly (lget θ i)) *
        (CM.mapB ι B).elemR (CM.mapC ι C) i := by
    simp only [θO]
    push_cast
    rfl
  have hN₀D := (Risch.GC.C5c.OverK.torsion_iff_red_C_ext hK ι C hn hl hA (D'.find b 1) σ hR hp2 hgood xA a hPA
    hxA ha hDi vA hvA _ hε θ θO hθO _ hsep _ hLg D N₀ hN₀ hred').2 htor
  exact principal_dvd C D hdvd hN₀D

end Run

end Risch.GC.C6c.D5
