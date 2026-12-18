import Risch.GC.C6c.RunA
import Risch.GC.R2RefuseSound
import Risch.GC.C6a.BCBridge
import Risch.AlgC.M4.P4.Irr

/-!
# ADR 0065 C6c-2 toward S10: irreducibility from the checked certificate; C6-3 (the degree of a realization)

`integrateMC0` answers only after `AC.checkAccept` passes on `absIrrDecide`'s certificate (D-C6c12-8, §28.14), so
the soundness proof reads irreducibility from the check, not from the producer:

* `irreducible_of_accept`, `irreducible_bc_of_accept`: `F` irreducible over `ℚ(x)` and over `K(x)` for every number
  field `K = NF P` (`checkAccept_map` at `Rat.castHom`, `accept_sound_any`, `irreducible_toPolyK_of_absIrr`);
* `CHyp` (the curve's shape and `F` irreducible over every field of characteristic `0`), `chyp_of_accept`;
* **C6-3** (ADR §15.9 (b)): `deg_C`, `[L : Ck(x)] = n` in every realization (Gauss's lemma over `Ck[x]`, as P4's
  `deg_P`), and `toGC`, GI's realization, whose `toFF : FF C → L` is a differential embedding;
* `toFF_aeltVal0`, `toFF_gF`: the run's FF-level values read in `L`; `rf_holds`: S2 transported to `L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSI (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-- `gin inp` has the same curve. -/
local instance factGinSI {inp : AlgInput} [h : Fact (Irreducible inp.C.toPolyK)] :
    Fact (Irreducible (M1.gin inp).C.toPolyK) := h

/-! ## (1) Irreducibility from the check -/

/-- A passing acceptance certificate makes `F` irreducible over `ℚ(x)`. -/
theorem irreducible_of_accept {C : Curve} {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) : Irreducible C.toPolyK :=
  R2.irreducible_toPolyK_of_absIrr (AC.accept_sound _ _ _ _ _ _ hA)

/-- … and over `K(x)` for every number field `K = NF P`. -/
theorem irreducible_bc_of_accept (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {C : Curve} {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) : Irreducible (C.baseChange (NF P)).toPolyK := by
  have hA' : AC.checkAccept (CM.mapC (Rat.castHom (NF P)) C) (CM.mapB (Rat.castHom (NF P)) B)
      (CM.mapMC (Rat.castHom (NF P)) mc) (CM.mapB (Rat.castHom (NF P)) Bi) (CM.mapMC (Rat.castHom (NF P)) mci) δ =
      true := by
    rw [AC.checkAccept_map]; exact hA
  have h := R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _ hA')
  rwa [C6a.mapC_rat] at h

/-! ## (2) C6-3: the degree of a realization -/

/-- The hypotheses the realization lemmas use: the shape, and `F` irreducible over every field of characteristic
`0` (in particular over every algebraically closed `Ck`). -/
structure CHyp (C : Curve) : Prop where
  hn : 2 ≤ C.n
  hl : C.low.length = C.n
  irr : ∀ (Ck : Type) [Field Ck] [CharZero Ck], Irreducible (C.toPoly.map (mapRingHom (algebraMap ℚ Ck)))

/-- A passing acceptance certificate on a curve of valid shape gives `CHyp`. -/
theorem chyp_of_accept {C : Curve} {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) : CHyp C := by
  refine ⟨hn, hl, fun Ck _ _ => ?_⟩
  classical
  have hA' : AC.checkAccept (CM.mapC (algebraMap ℚ Ck) C) (CM.mapB (algebraMap ℚ Ck) B)
      (CM.mapMC (algebraMap ℚ Ck) mc) (CM.mapB (algebraMap ℚ Ck) Bi) (CM.mapMC (algebraMap ℚ Ck) mci) δ = true := by
    rw [AC.checkAccept_map]; exact hA
  have h := AC.irreducible_of_checkAccept _ _ _ _ _ _ hA'
  rwa [AC.toPoly_mapC] at h

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- `f` is irreducible over `Ck⟮x⟯` (Gauss's lemma over `Ck[x]`, as P4's `fK_irreducible_P`). -/
theorem fK_irreducible_C (hC : CHyp inp.C) : Irreducible R.fK := by
  have h : Irreducible (inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck)))) := by
    rw [← Polynomial.map_map]
    exact (Monic.irreducible_iff_irreducible_map_fraction_map (M4.P4.FCk_monic Ck inp.C)).1 (hC.irr Ck)
  have he : R.fK = (inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp
      (mapRingHom (algebraMap ℚ Ck)))).map R.eψ.toRingHom := by
    rw [AlgReal.fK, Polynomial.map_map]; rfl
  rw [he]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv R.eψ)).2 h

/-- **C6-3.** `[L : Ck⟮x⟯] = n` in every realization of a `CHyp` curve. -/
theorem deg_C (hC : CHyp inp.C) : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n :=
  R.deg_of (fK_irreducible_C R hC)

/-- GI's realization of a realization of a `CHyp` curve. -/
noncomputable def toGC (hC : CHyp inp.C) : GReal (M1.gin inp) Ck L := R.toGd (deg_C R hC)

variable [Fact (Irreducible inp.C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF inp.C)

/-- `toFF` on `FF inp.C`. -/
noncomputable def phiC (hC : CHyp inp.C) : FF inp.C →+* L := (toGC R hC).toFF

lemma phiC_injective (hC : CHyp inp.C) : Function.Injective (phiC R hC) := (phiC R hC).injective

lemma phiC_deriv (hC : CHyp inp.C) (z : FF inp.C) : phiC R hC (z′) = (phiC R hC z)′ :=
  (toGC R hC).toFF_deriv z

lemma phiC_alg (hC : CHyp inp.C) (q : ℚ[X]) : phiC R hC (ιA q) = aeval R.x q := by
  rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF inp.C), AdjoinRoot.algebraMap_eq]
  exact ((toGC R hC).toFF_of _).trans ((toGC R hC).Φ₀_algebraMap q)

lemma phiC_yF (hC : CHyp inp.C) : phiC R hC (yF inp.C) = R.y := (toGC R hC).toFF_root

/-- A row at `z = 0` is `R.kx 0`. -/
lemma aeval_rowAt0 (a : List PQ) : aeval R.x (rowAt0 a) = R.kx 0 a := by
  rw [rowAt0, map_sum, AlgReal.kx]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_C, AlgC.cval, Polynomial.eval₂_at_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, IsScalarTower.algebraMap_apply ℚ Ck L]

lemma phiC_aeltVal0 (hC : CHyp inp.C) (e : AElt) : phiC R hC (aeltVal0 inp.C e) = R.eval 0 e := by
  rw [aeltVal0, map_div₀, map_sum, phiC_alg, aeval_rowAt0, AlgReal.eval]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, phiC_alg, aeval_rowAt0, phiC_yF]

lemma phiC_gF (hC : CHyp inp.C) : phiC R hC (gF inp) = R.gVal := by
  rw [gF, map_div₀, map_sum, phiC_alg, AlgReal.gVal]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, phiC_alg, phiC_yF]
  rfl

/-- **S2 in a realization**: the residue-free branch's `integral` answer has no blocks, a nonzero denominator at
`z = 0`, and differentiates to the integrand in `L`. -/
theorem rf_holds (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) (a : AlgAntider2)
    (h : residueFreeC inp B mc δ = .integral a) :
    a.blocks = [] ∧ R.kx 0 a.v.den ≠ 0 ∧ R.gVal = (R.eval 0 a.v)′ := by
  obtain ⟨hb, hden, hder⟩ := residueFreeC_deriv inp hA hd a h
  refine ⟨hb, ?_, ?_⟩
  · rw [← aeval_rowAt0, ← phiC_alg R hC]
    exact (map_ne_zero_iff _ (phiC_injective R hC)).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (FF inp.C))).2 hden)
  · rw [← phiC_gF R hC, ← hder, ← phiC_aeltVal0 R hC]
    exact phiC_deriv R hC _

end Real

end Risch.GC.C6c
